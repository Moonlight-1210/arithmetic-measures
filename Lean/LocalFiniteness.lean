import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Data.Countable.Defs
import Mathlib.Tactic

/-!
# Automatic local finiteness and countability of separated systems (Lemma 2.1)

Formalizes Lemma 2.1 (`lem:local-finite`) of *Arithmetic measures under
logarithmic constraints: rigidity, exposed faces and the trace problem*:
- Under separatedness axiom (1.1), for any fixed degree `d ≥ 1` and complexity
  bound `B ≥ 0`, only finitely many configurations `(Z_i, ℓ_i)` with `d_i = d`,
  `0 ≤ ℓ_i ≤ B`, and `∀ a, ‖Z_i a‖ ≤ exp B` can exist.
- Taking the union over `d ≤ ⌊B⌋` shows `{i | d_i + h_i ≤ B}` is finite for
  every `B > 0`, and taking the countable union over `B : ℕ` proves that the
  index set `I` is countable.
-/

namespace LocalFiniteness

open Real Filter Topology Finset

/-- A separated system of finite complex configurations `(Z_i, ℓ_i)` of positive
degrees `deg i ≥ 1` satisfying the pairwise separation axiom (1.1):
for `i ≠ j`, `deg j * ℓ i + deg i * ℓ j + ∑ a, ∑ b, log ‖Z_i a - Z_j b‖ ≥ 0`. -/
structure SeparatedSystem (ι : Type*) where
  deg : ι → ℕ
  deg_pos : ∀ i, 1 ≤ deg i
  ell : ι → ℝ
  ell_nonneg : ∀ i, 0 ≤ ell i
  pts : ∀ i, Fin (deg i) → ℂ
  disjoint : ∀ {i j : ι}, i ≠ j → ∀ a b, pts i a ≠ pts j b
  sep1 : ∀ {i j : ι}, i ≠ j →
    0 ≤ (deg j : ℝ) * ell i + (deg i : ℝ) * ell j +
        ∑ a : Fin (deg i), ∑ b : Fin (deg j), Real.log ‖pts i a - pts j b‖

/-- Complexity `d_i + h_i` bounded by `B` implies `deg i ≤ ⌊B⌋`, `ell i ≤ B`,
and `‖pts i a‖ ≤ exp B`. We prove finiteness at each fixed degree `d ≥ 1`. -/
theorem finite_fixed_deg {ι : Type*} (S : SeparatedSystem ι)
    (d : ℕ) (hd : 1 ≤ d) (B : ℝ) (hB : 0 ≤ B) :
    Set.Finite {i : ι | S.deg i = d ∧ S.ell i ≤ B ∧ ∀ a, ‖S.pts i a‖ ≤ Real.exp B} := by
  by_contra hinf
  have hInf : Set.Infinite {i : ι | S.deg i = d ∧ S.ell i ≤ B ∧ ∀ a, ‖S.pts i a‖ ≤ Real.exp B} :=
    hinf
  -- Extract an injective sequence in the bounded set
  let e := hInf.natEmbedding
  let seq : ℕ → ι := fun n => (e n).1
  have hseq_inj : Function.Injective seq := fun m n hmn =>
    e.injective (Subtype.ext hmn)
  have hseq_mem : ∀ n, S.deg (seq n) = d ∧ S.ell (seq n) ≤ B ∧
      ∀ a, ‖S.pts (seq n) a‖ ≤ Real.exp B := fun n => (e n).2
  -- Map each `seq n` into the compact cube `Metric.closedBall (0 : ℂ) (exp B)` in `Fin d → ℂ`
  let f : ℕ → (Fin d → ℂ) := fun n a => S.pts (seq n) (a.cast (hseq_mem n).1.symm)
  let K : Set (Fin d → ℂ) := Set.pi Set.univ (fun _ => Metric.closedBall (0 : ℂ) (Real.exp B))
  have hK_compact : IsCompact K :=
    isCompact_univ_pi fun _ => isCompact_closedBall (0 : ℂ) (Real.exp B)
  have hf_mem : ∀ n, f n ∈ K := by
    intro n a _
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (hseq_mem n).2.2 _
  obtain ⟨x, _hxK, φ, hφ_mono, hφ_lim⟩ := hK_compact.tendsto_subseq hf_mem
  -- Coordinate `0 : Fin d` converges, hence is Cauchy
  let a0 : Fin d := ⟨0, hd⟩
  have hlim0 : Tendsto (fun n => f (φ n) a0) atTop (𝓝 (x a0)) :=
    (continuous_apply a0).continuousAt.tendsto.comp hφ_lim
  have hcauchy0 : CauchySeq (fun n => f (φ n) a0) := hlim0.cauchySeq
  -- Choose `ε > 0` small enough that `2 d B + (d^2 - 1) log(2 exp B) + log ε < 0`
  let M : ℝ := 2 * (d : ℝ) * B + ((d : ℝ) ^ 2 - 1) * Real.log (2 * Real.exp B)
  let ε : ℝ := Real.exp (-M - 1)
  have hε_pos : 0 < ε := Real.exp_pos _
  rw [Metric.cauchySeq_iff] at hcauchy0
  obtain ⟨N, hN⟩ := hcauchy0 ε hε_pos
  have hdist : dist (f (φ N) a0) (f (φ (N + 1)) a0) < ε :=
    hN N le_rfl (N + 1) (Nat.le_succ N)
  have hne : seq (φ N) ≠ seq (φ (N + 1)) := by
    intro heq
    have := hseq_inj heq
    have := hφ_mono.injective this
    omega
  -- Apply separatedness axiom (1.1) to `i = seq (φ N)`, `j = seq (φ (N + 1))`
  set i := seq (φ N)
  set j := seq (φ (N + 1))
  have hi_deg : S.deg i = d := (hseq_mem (φ N)).1
  have hj_deg : S.deg j = d := (hseq_mem (φ (N + 1))).1
  have hsep := S.sep1 hne
  -- Reindex the double sum to `Fin d × Fin d`
  have hsum_eq :
      ∑ a : Fin (S.deg i), ∑ b : Fin (S.deg j), Real.log ‖S.pts i a - S.pts j b‖ =
      ∑ p : Fin d × Fin d, Real.log ‖f (φ N) p.1 - f (φ (N + 1)) p.2‖ := by
    rw [Fintype.sum_prod_type]
    refine Fintype.sum_equiv (finCongr hi_deg) _ _ fun a => ?_
    refine Fintype.sum_equiv (finCongr hj_deg) _ _ fun b => ?_
    simp [f, i, j]
  rw [hsum_eq, hi_deg, hj_deg] at hsep
  -- Bound the `(a0, a0)` term by `log ε = -M - 1`, and every other term by `log(2 exp B)`
  have h2exp_pos : 0 < 2 * Real.exp B := by positivity
  have hterm_le : ∀ p : Fin d × Fin d,
      Real.log ‖f (φ N) p.1 - f (φ (N + 1)) p.2‖ ≤ Real.log (2 * Real.exp B) := by
    intro p
    by_cases h0 : ‖f (φ N) p.1 - f (φ (N + 1)) p.2‖ = 0
    · rw [h0, Real.log_zero]
      exact Real.log_nonneg (by
        have : 1 ≤ Real.exp B := Real.one_le_exp hB
        linarith)
    · have hpos : 0 < ‖f (φ N) p.1 - f (φ (N + 1)) p.2‖ :=
        lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
      apply Real.log_le_log hpos
      have h1 : ‖f (φ N) p.1‖ ≤ Real.exp B := (hseq_mem (φ N)).2.2 _
      have h2 : ‖f (φ (N + 1)) p.2‖ ≤ Real.exp B := (hseq_mem (φ (N + 1))).2.2 _
      calc ‖f (φ N) p.1 - f (φ (N + 1)) p.2‖
          ≤ ‖f (φ N) p.1‖ + ‖f (φ (N + 1)) p.2‖ := norm_sub_le _ _
        _ ≤ 2 * Real.exp B := by linarith
  have hdiag_le : Real.log ‖f (φ N) a0 - f (φ (N + 1)) a0‖ ≤ -M - 1 := by
    rw [dist_eq_norm] at hdist
    have hne_pt : f (φ N) a0 ≠ f (φ (N + 1)) a0 :=
      S.disjoint hne _ _
    have hpos : 0 < ‖f (φ N) a0 - f (φ (N + 1)) a0‖ :=
      norm_pos_iff.mpr (sub_ne_zero.mpr hne_pt)
    calc Real.log ‖f (φ N) a0 - f (φ (N + 1)) a0‖
        ≤ Real.log ε := Real.log_le_log hpos (le_of_lt hdist)
      _ = -M - 1 := Real.log_exp _
  have hsum_ub :
      ∑ p : Fin d × Fin d, Real.log ‖f (φ N) p.1 - f (φ (N + 1)) p.2‖ ≤
      (-M - 1) + ((d : ℝ) ^ 2 - 1) * Real.log (2 * Real.exp B) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (a0, a0))]
    have hrest :
        ∑ p ∈ Finset.univ.erase (a0, a0), Real.log ‖f (φ N) p.1 - f (φ (N + 1)) p.2‖ ≤
        ((d : ℝ) ^ 2 - 1) * Real.log (2 * Real.exp B) := by
      calc ∑ p ∈ Finset.univ.erase (a0, a0), Real.log ‖f (φ N) p.1 - f (φ (N + 1)) p.2‖
          ≤ ∑ _p ∈ Finset.univ.erase (a0, a0), Real.log (2 * Real.exp B) :=
            Finset.sum_le_sum fun p _ => hterm_le p
        _ = ((Finset.univ.erase (a0, a0)).card : ℝ) * Real.log (2 * Real.exp B) := by
            simp [Finset.sum_const]
        _ = ((d : ℝ) ^ 2 - 1) * Real.log (2 * Real.exp B) := by
            have hcard : (Finset.univ.erase (a0, a0) : Finset (Fin d × Fin d)).card = d * d - 1 := by
              rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
                Fintype.card_prod, Fintype.card_fin]
            have hdd : 1 ≤ d * d := Nat.mul_le_mul hd hd
            rw [hcard, Nat.cast_sub hdd, Nat.cast_mul, Nat.cast_one, sq]
    linarith
  have hell_i : S.ell i ≤ B := (hseq_mem (φ N)).2.1
  have hell_j : S.ell j ≤ B := (hseq_mem (φ (N + 1))).2.1
  have hd_nonneg : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
  have hell_sum : (d : ℝ) * S.ell i + (d : ℝ) * S.ell j ≤ 2 * (d : ℝ) * B := by nlinarith
  dsimp only [M] at hsum_ub
  linarith

/-- Full Lemma 2.1: for every `B ≥ 0`, only finitely many indices satisfy
`deg i ≤ ⌊B⌋`, `ell i ≤ B`, and `∀ a, ‖pts i a‖ ≤ exp B`; consequently `ι` is countable. -/
theorem finite_bounded_complexity {ι : Type*} (S : SeparatedSystem ι)
    (B : ℝ) (hB : 0 ≤ B) :
    Set.Finite {i : ι | (S.deg i : ℝ) ≤ B ∧ S.ell i ≤ B ∧ ∀ a, ‖S.pts i a‖ ≤ Real.exp B} := by
  have hsub :
      {i : ι | (S.deg i : ℝ) ≤ B ∧ S.ell i ≤ B ∧ ∀ a, ‖S.pts i a‖ ≤ Real.exp B} ⊆
      ⋃ d ∈ Finset.Icc 1 (Nat.floor B),
        {i : ι | S.deg i = d ∧ S.ell i ≤ B ∧ ∀ a, ‖S.pts i a‖ ≤ Real.exp B} := by
    intro i hi
    simp only [Set.mem_iUnion, Finset.mem_Icc, Set.mem_ofPred_eq]
    exact ⟨S.deg i, ⟨S.deg_pos i, Nat.le_floor hi.1⟩, rfl, hi.2.1, hi.2.2⟩
  refine Set.Finite.subset ?_ hsub
  refine (Finset.finite_toSet _).biUnion fun d hd => ?_
  exact finite_fixed_deg S d (Finset.mem_Icc.mp hd).1 B hB

theorem index_countable {ι : Type*} (S : SeparatedSystem ι) : Countable ι := by
  have huniv : (Set.univ : Set ι) =
      ⋃ n : ℕ, {i : ι | (S.deg i : ℝ) ≤ (n : ℝ) ∧ S.ell i ≤ (n : ℝ) ∧
        ∀ a, ‖S.pts i a‖ ≤ Real.exp (n : ℝ)} := by
    ext i
    simp only [Set.mem_univ, Set.mem_iUnion, Set.mem_ofPred_eq, true_iff]
    -- Find `n : ℕ` exceeding `deg i`, `ell i`, and `log(1 + max ‖pts i a‖)`
    let M : ℝ := ∑ a : Fin (S.deg i), ‖S.pts i a‖
    obtain ⟨n, hn⟩ := exists_nat_gt (max (max (S.deg i : ℝ) (S.ell i)) (Real.log (1 + M)))
    refine ⟨n, ?_, ?_, ?_⟩
    · exact le_of_lt (lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_left _ _)) hn)
    · exact le_of_lt (lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_left _ _)) hn)
    · intro a
      have ha_le : ‖S.pts i a‖ ≤ M :=
        Finset.single_le_sum (fun b _ => norm_nonneg (S.pts i b)) (Finset.mem_univ a)
      have hM0 : 0 ≤ M := Finset.sum_nonneg fun b _ => norm_nonneg _
      have h1M : 0 < 1 + M := by linarith
      have hlog_lt : Real.log (1 + M) < (n : ℝ) :=
        lt_of_le_of_lt (le_max_right _ _) hn
      have hexp : 1 + M ≤ Real.exp (n : ℝ) := by
        have := Real.exp_le_exp.mpr (le_of_lt hlog_lt)
        rwa [Real.exp_log h1M] at this
      linarith
  have hcount : (Set.univ : Set ι).Countable := by
    rw [huniv]
    exact Set.countable_iUnion fun n =>
      (finite_bounded_complexity S (n : ℝ) (Nat.cast_nonneg n)).countable
  exact Set.countable_univ_iff.mp hcount

#print axioms finite_fixed_deg
#print axioms finite_bounded_complexity
#print axioms index_countable

end LocalFiniteness
