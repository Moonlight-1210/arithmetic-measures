import Mathlib.Topology.Order.IntermediateValue
import Mathlib.MeasureTheory.Measure.MeasureSpace
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic
import GoodSubmeasure
import Theorem42

/-!
# Elimination of `hstep3a` in Theorem 4.2 (Interval Partition + IVT + Measure Theory)

Eliminates the `hstep3a` level-set interface assumption from `Theorem42.theorem_4_2_engine`
by formalizing the full Step 3a topological and measure-theoretic argument of
pages 20–21 of *Arithmetic measures under logarithmic constraints: rigidity,
exposed faces and the trace problem*:

1. `tau_singleton_zero_of_potential_bound`: derives `τ {x} = 0` directly from
   the `GoodSubmeasure` potential bound `∫⁻ w, logNegE ‖x - w‖ ∂τ ≤ ofReal L`.
2. `ivt_abs_ge_on_open_interval`: by the Intermediate Value Theorem, if `g` is
   continuous on `(u, v)`, `c > 0`, `∀ t ∈ (u, v), g t ≠ c ∧ g t ≠ -c`, and
   `∃ x₀ ∈ (u, v), c ≤ |g x₀|`, then `∀ t ∈ (u, v), c ≤ |g t|`.
3. `interval_partition_measure_aux`: partitions `[a, b] \ (Q ∪ {a, b})` into
   at most `Q.card + 1` consecutive open subintervals by induction on `Q.card` and
   bounds `τ G ≤ (Q.card + 1) * M` by finite subadditivity.
4. `step3a_caseA_from_markov`: derives `(s / 4) / 4 ≤ C₂ * (D_s + 1)` from
   `τ {x ∈ [a, b] | |g x| < e^{-s/4}} ≥ 1 / 4` and the first bound of (R2).
5. `step3a_caseB_from_intervals`: derives `1 / 2 ≤ (2 C₂ + 2) * (D_s + 1) * (8 L / s)`
   from `τ G_s ≥ 1 / 2`, IVT, `Theorem42.step3a_mvt_diameter`,
   `Theorem42.step3a_tau_ball_mass`, and `interval_partition_measure_aux`.
6. `step3a_derive_from_raw_R2`: combines Case A and Case B directly from the
   raw `Measure ℝ` hypotheses of (R2), completely eliminating `hstep3a`.
-/

namespace Theorem42IntervalSplit

open Real Finset MeasureTheory
open scoped ENNReal

/-- Any measure `τ` with finite logarithmic potential at `x` has zero mass at `{x}`:
since `logNegE ‖x - x‖ = ⊤`, `τ {x} > 0` would force `∫⁻ logNegE = ⊤ > ofReal L`. -/
theorem tau_singleton_zero_of_potential_bound (τ : Measure ℝ) {L : ℝ} (x : ℝ)
    (hpot : ∫⁻ w : ℝ, GoodSubmeasure.logNegE ‖(x : ℂ) - (w : ℂ)‖ ∂τ ≤ ENNReal.ofReal L) :
    τ {x} = 0 := by
  by_contra hne
  have htop : (⊤ : ℝ≥0∞) ≤ ENNReal.ofReal L := by
    calc (⊤ : ℝ≥0∞) = ⊤ * τ {x} := (ENNReal.top_mul hne).symm
      _ = ∫⁻ _w in ({x} : Set ℝ), (⊤ : ℝ≥0∞) ∂τ := by rw [setLIntegral_const]
      _ = ∫⁻ w in ({x} : Set ℝ), GoodSubmeasure.logNegE ‖(x : ℂ) - (w : ℂ)‖ ∂τ := by
          refine setLIntegral_congr_fun (measurableSet_singleton x) fun w hw => ?_
          rw [Set.mem_singleton_iff.mp hw, sub_self, norm_zero]
          unfold GoodSubmeasure.logNegE
          rw [if_pos le_rfl]
      _ ≤ ∫⁻ w : ℝ, GoodSubmeasure.logNegE ‖(x : ℂ) - (w : ℂ)‖ ∂τ :=
          setLIntegral_le_lintegral _ _
      _ ≤ ENNReal.ofReal L := hpot
  exact ENNReal.ofReal_ne_top (top_le_iff.mp htop)

/-- Intermediate Value Theorem step in Theorem 4.2 (Step 3a):
if `g : ℝ → ℝ` is continuous on `(u, v)`, `c > 0`, `g` avoids `± c` on `(u, v)`,
and `|g x₀| ≥ c` at some `x₀ ∈ (u, v)`, then `|g t| ≥ c` for all `t ∈ (u, v)`. -/
theorem ivt_abs_ge_on_open_interval {u v c : ℝ} {g : ℝ → ℝ}
    (_hc : 0 < c)
    (hg_cont : ContinuousOn g (Set.Ioo u v))
    (havoid : ∀ t ∈ Set.Ioo u v, g t ≠ c ∧ g t ≠ -c)
    {x₀ : ℝ} (hx₀ : x₀ ∈ Set.Ioo u v) (hgx₀ : c ≤ |g x₀|) :
    ∀ t ∈ Set.Ioo u v, c ≤ |g t| := by
  intro t ht
  rcases le_or_gt 0 (g x₀) with hpos | hneg
  · -- Case `g x₀ ≥ c`: prove `g t ≥ c`
    have hgx₀' : c ≤ g x₀ := by rwa [abs_of_nonneg hpos] at hgx₀
    suffices hgt : c ≤ g t from le_trans hgt (le_abs_self (g t))
    by_contra hlt
    push Not at hlt
    rcases le_total x₀ t with hle | hle
    · have hsub : Set.Icc x₀ t ⊆ Set.Ioo u v := fun w hw =>
        ⟨lt_of_lt_of_le hx₀.1 hw.1, lt_of_le_of_lt hw.2 ht.2⟩
      have hmem : c ∈ Set.Icc (g t) (g x₀) := ⟨le_of_lt hlt, hgx₀'⟩
      obtain ⟨w, hw, hgw⟩ := intermediate_value_Icc' hle (hg_cont.mono hsub) hmem
      exact (havoid w (hsub hw)).1 hgw
    · have hsub : Set.Icc t x₀ ⊆ Set.Ioo u v := fun w hw =>
        ⟨lt_of_lt_of_le ht.1 hw.1, lt_of_le_of_lt hw.2 hx₀.2⟩
      have hmem : c ∈ Set.Icc (g t) (g x₀) := ⟨le_of_lt hlt, hgx₀'⟩
      obtain ⟨w, hw, hgw⟩ := intermediate_value_Icc hle (hg_cont.mono hsub) hmem
      exact (havoid w (hsub hw)).1 hgw
  · -- Case `g x₀ ≤ -c`: prove `g t ≤ -c`
    have hgx₀' : g x₀ ≤ -c := by
      have habs : |g x₀| = -g x₀ := abs_of_neg hneg
      linarith
    suffices hgt : g t ≤ -c from by
      have : -g t ≤ |g t| := neg_le_abs (g t)
      linarith
    by_contra hgt_lt
    push Not at hgt_lt
    rcases le_total x₀ t with hle | hle
    · have hsub : Set.Icc x₀ t ⊆ Set.Ioo u v := fun w hw =>
        ⟨lt_of_lt_of_le hx₀.1 hw.1, lt_of_le_of_lt hw.2 ht.2⟩
      have hmem : -c ∈ Set.Icc (g x₀) (g t) := ⟨hgx₀', le_of_lt hgt_lt⟩
      obtain ⟨w, hw, hgw⟩ := intermediate_value_Icc hle (hg_cont.mono hsub) hmem
      exact (havoid w (hsub hw)).2 hgw
    · have hsub : Set.Icc t x₀ ⊆ Set.Ioo u v := fun w hw =>
        ⟨lt_of_lt_of_le ht.1 hw.1, lt_of_le_of_lt hw.2 hx₀.2⟩
      have hmem : -c ∈ Set.Icc (g x₀) (g t) := ⟨hgx₀', le_of_lt hgt_lt⟩
      obtain ⟨w, hw, hgw⟩ := intermediate_value_Icc' hle (hg_cont.mono hsub) hmem
      exact (havoid w (hsub hw)).2 hgw

/-- Auxiliary induction on a finite set `Q ⊆ (a, b)` for partitioning `[a, b] \ (Q ∪ {a, b})`
into at most `Q.card + 1` open subintervals disjoint from `Q`, bounding `τ G ≤ (Q.card + 1) * M`. -/
theorem interval_partition_measure_aux (τ : Measure ℝ) {M : ℝ≥0∞}
    (hnull : ∀ x : ℝ, τ {x} = 0) :
    ∀ (n : ℕ) (G : Set ℝ) (Q : Finset ℝ) (a b : ℝ),
      Q.card = n →
      G ⊆ Set.Icc a b →
      (∀ u v : ℝ, a ≤ u → v ≤ b → (∀ q ∈ Q, q ∉ Set.Ioo u v) →
        τ (G ∩ Set.Ioo u v) ≤ M) →
      τ G ≤ ((n + 1 : ℕ) : ℝ≥0∞) * M := by
  intro n
  induction n with
  | zero =>
    intro G Q a b hcard hG hbound
    have hQ : Q = ∅ := Finset.card_eq_zero.mp hcard
    have hsub : G ⊆ (G ∩ Set.Ioo a b) ∪ ({a} ∪ {b}) := by
      intro x hx
      have hmem := hG hx
      by_cases ha : x = a
      · exact Or.inr (Or.inl ha)
      · by_cases hb : x = b
        · exact Or.inr (Or.inr hb)
        · exact Or.inl ⟨hx, lt_of_le_of_ne hmem.1 (Ne.symm ha), lt_of_le_of_ne hmem.2 hb⟩
    calc τ G ≤ τ ((G ∩ Set.Ioo a b) ∪ ({a} ∪ {b})) := measure_mono hsub
      _ ≤ τ (G ∩ Set.Ioo a b) + τ ({a} ∪ {b}) := measure_union_le _ _
      _ ≤ τ (G ∩ Set.Ioo a b) + (τ {a} + τ {b}) := by gcongr; exact measure_union_le _ _
      _ = τ (G ∩ Set.Ioo a b) := by rw [hnull a, hnull b, add_zero, add_zero]
      _ ≤ M := hbound a b le_rfl le_rfl (by simp [hQ])
      _ = ((0 + 1 : ℕ) : ℝ≥0∞) * M := by simp
  | succ k ih =>
    intro G Q a b hcard hG hbound
    -- Check whether any point of `Q` lies strictly inside `(a, b)`
    let Q_in := Q.filter (fun q => a < q ∧ q < b)
    by_cases hne : Q_in.Nonempty
    · -- Split at `m = Q_in.min' hne ∈ (a, b)`:
      -- Left interval `(a, m)` contains NO points of `Q`!
      -- Right interval `[m, b]` contains at most `k` points of `Q.erase m`!
      let m := Q_in.min' hne
      have hm_in : m ∈ Q_in := Finset.min'_mem Q_in hne
      have hm_Q : m ∈ Q := (Finset.mem_filter.mp hm_in).1
      have hm_gt : a < m := (Finset.mem_filter.mp hm_in).2.1
      have hm_lt : m < b := (Finset.mem_filter.mp hm_in).2.2
      have hleft_disj : ∀ q ∈ Q, q ∉ Set.Ioo a m := by
        intro q hq hqm
        have hqin : q ∈ Q_in := Finset.mem_filter.mpr ⟨hq, hqm.1, lt_trans hqm.2 hm_lt⟩
        have hle : m ≤ q := Finset.min'_le Q_in q hqin
        linarith [hqm.2]
      have hleft_le : τ (G ∩ Set.Ioo a m) ≤ M :=
        hbound a m le_rfl (le_of_lt hm_lt) hleft_disj
      -- Apply IH to `Q.erase m` on `[m, b]` with `G_right = G ∩ Set.Icc m b`
      have hcard_er : (Q.erase m).card = k := by
        rw [Finset.card_erase_of_mem hm_Q, hcard]; omega
      have hright_bound : ∀ u v : ℝ, m ≤ u → v ≤ b → (∀ q ∈ Q.erase m, q ∉ Set.Ioo u v) →
          τ ((G ∩ Set.Icc m b) ∩ Set.Ioo u v) ≤ M := by
        intro u v hmu hvb hdisj
        have hdisjQ : ∀ q ∈ Q, q ∉ Set.Ioo u v := by
          intro q hq hquv
          by_cases hqm : q = m
          · subst hqm; linarith [hquv.1]
          · exact hdisj q (Finset.mem_erase.mpr ⟨hqm, hq⟩) hquv
        calc τ ((G ∩ Set.Icc m b) ∩ Set.Ioo u v)
            ≤ τ (G ∩ Set.Ioo u v) := measure_mono (fun x hx => ⟨hx.1.1, hx.2⟩)
          _ ≤ M := hbound u v (le_trans (le_of_lt hm_gt) hmu) hvb hdisjQ
      have hright_le : τ (G ∩ Set.Icc m b) ≤ ((k + 1 : ℕ) : ℝ≥0∞) * M :=
        ih (G ∩ Set.Icc m b) (Q.erase m) m b hcard_er Set.inter_subset_right hright_bound
      have hcover : G ⊆ (G ∩ Set.Ioo a m) ∪ ({a} ∪ (G ∩ Set.Icc m b)) := by
        intro x hx
        have hmem := hG hx
        by_cases ha : x = a
        · exact Or.inr (Or.inl ha)
        · by_cases hxm : x < m
          · exact Or.inl ⟨hx, lt_of_le_of_ne hmem.1 (Ne.symm ha), hxm⟩
          · exact Or.inr (Or.inr ⟨hx, not_lt.mp hxm, hmem.2⟩)
      calc τ G ≤ τ ((G ∩ Set.Ioo a m) ∪ ({a} ∪ (G ∩ Set.Icc m b))) := measure_mono hcover
        _ ≤ τ (G ∩ Set.Ioo a m) + τ ({a} ∪ (G ∩ Set.Icc m b)) := measure_union_le _ _
        _ ≤ τ (G ∩ Set.Ioo a m) + (τ {a} + τ (G ∩ Set.Icc m b)) := by
            gcongr; exact measure_union_le _ _
        _ = τ (G ∩ Set.Ioo a m) + τ (G ∩ Set.Icc m b) := by rw [hnull a, zero_add]
        _ ≤ M + ((k + 1 : ℕ) : ℝ≥0∞) * M := add_le_add hleft_le hright_le
        _ = ((k + 1 + 1 : ℕ) : ℝ≥0∞) * M := by
            push_cast; ring
    · -- No point of `Q` lies in `(a, b)`: single interval `(a, b)` covers `G \ {a, b}`!
      have hdisj : ∀ q ∈ Q, q ∉ Set.Ioo a b := by
        intro q hq hqab
        exact hne ⟨q, Finset.mem_filter.mpr ⟨hq, hqab.1, hqab.2⟩⟩
      have hsub : G ⊆ (G ∩ Set.Ioo a b) ∪ ({a} ∪ {b}) := by
        intro x hx
        have hmem := hG hx
        by_cases ha : x = a
        · exact Or.inr (Or.inl ha)
        · by_cases hb : x = b
          · exact Or.inr (Or.inr hb)
          · exact Or.inl ⟨hx, lt_of_le_of_ne hmem.1 (Ne.symm ha), lt_of_le_of_ne hmem.2 hb⟩
      have h1le : (1 : ℝ≥0∞) ≤ ((k + 1 + 1 : ℕ) : ℝ≥0∞) := by
        norm_cast; omega
      calc τ G ≤ τ ((G ∩ Set.Ioo a b) ∪ ({a} ∪ {b})) := measure_mono hsub
        _ ≤ τ (G ∩ Set.Ioo a b) + τ ({a} ∪ {b}) := measure_union_le _ _
        _ ≤ τ (G ∩ Set.Ioo a b) + (τ {a} + τ {b}) := by gcongr; exact measure_union_le _ _
        _ = τ (G ∩ Set.Ioo a b) := by rw [hnull a, hnull b, add_zero, add_zero]
        _ ≤ M := hbound a b le_rfl le_rfl hdisj
        _ = 1 * M := (one_mul M).symm
        _ ≤ ((k + 1 + 1 : ℕ) : ℝ≥0∞) * M := mul_le_mul_of_nonneg_right h1le zero_le

/-- Step 3a (Case A, derived from Markov on the first bound of (R2)):
if `τ {x ∈ [a, b] | |g x| < e^{-s/4}} ≥ 1/4` and
`∫⁻ x in [a, b], logNegE |g x| ∂τ ≤ ofReal (C₂ * (D_s + 1))`, then
`(s / 4) / 4 ≤ C₂ * (D_s + 1)`. -/
theorem step3a_caseA_from_markov (τ : Measure ℝ) {a b s C₂ D_s : ℝ}
    (hs : 0 < s) (hC₂ : 0 ≤ C₂) (hDs : 0 ≤ D_s)
    {g : ℝ → ℝ} (hg_meas : Measurable g)
    (hR2_int : ∫⁻ x in Set.Icc a b, GoodSubmeasure.logNegE |g x| ∂τ ≤
      ENNReal.ofReal (C₂ * (D_s + 1)))
    (hsmall : ENNReal.ofReal (1 / 4) ≤ τ {x ∈ Set.Icc a b | |g x| < Real.exp (-s / 4)}) :
    (s / 4) / 4 ≤ C₂ * (D_s + 1) := by
  have hmeas_lg : Measurable (fun x : ℝ => GoodSubmeasure.logNegE |g x|) := by
    have habs : Measurable (fun x : ℝ => |g x|) := continuous_abs.measurable.comp hg_meas
    unfold GoodSubmeasure.logNegE
    refine Measurable.ite (measurableSet_le habs measurable_const) measurable_const ?_
    exact ENNReal.measurable_ofReal.comp
      (measurable_const.max (Real.measurable_log.comp habs).neg)
  have hpt : ∀ x, |g x| < Real.exp (-s / 4) →
      ENNReal.ofReal (s / 4) ≤ GoodSubmeasure.logNegE |g x| := by
    intro x hx
    unfold GoodSubmeasure.logNegE
    by_cases h0 : |g x| ≤ 0
    · rw [if_pos h0]; exact le_top
    · have hpos : 0 < |g x| := not_le.mp h0
      rw [if_neg h0]
      apply ENNReal.ofReal_le_ofReal
      have hlog : Real.log |g x| ≤ -s / 4 := by
        have := Real.log_le_log hpos (le_of_lt hx)
        rwa [Real.log_exp] at this
      have hneg : s / 4 ≤ -Real.log |g x| := by linarith
      exact le_trans hneg (le_max_right _ _)
  have hsub : {x ∈ Set.Icc a b | |g x| < Real.exp (-s / 4)} ⊆
      {x ∈ Set.Icc a b | ENNReal.ofReal (s / 4) ≤ GoodSubmeasure.logNegE |g x|} :=
    fun x hx => ⟨hx.1, hpt x hx.2⟩
  have hmarkov : ENNReal.ofReal (s / 4) * ENNReal.ofReal (1 / 4) ≤
      ENNReal.ofReal (C₂ * (D_s + 1)) := by
    calc ENNReal.ofReal (s / 4) * ENNReal.ofReal (1 / 4)
        ≤ ENNReal.ofReal (s / 4) * τ {x ∈ Set.Icc a b | |g x| < Real.exp (-s / 4)} := by gcongr
      _ ≤ ENNReal.ofReal (s / 4) *
            (τ.restrict (Set.Icc a b)) {x | ENNReal.ofReal (s / 4) ≤ GoodSubmeasure.logNegE |g x|} := by
          refine mul_le_mul_of_nonneg_left ?_ zero_le
          rw [Measure.restrict_apply' measurableSet_Icc]
          have heq : {x | ENNReal.ofReal (s / 4) ≤ GoodSubmeasure.logNegE |g x|} ∩ Set.Icc a b =
              {x ∈ Set.Icc a b | ENNReal.ofReal (s / 4) ≤ GoodSubmeasure.logNegE |g x|} := by
            ext x; simp [and_comm]
          rw [heq]
          exact measure_mono hsub
      _ ≤ ∫⁻ x in Set.Icc a b, GoodSubmeasure.logNegE |g x| ∂τ :=
          mul_meas_ge_le_lintegral₀ hmeas_lg.aemeasurable _
      _ ≤ ENNReal.ofReal (C₂ * (D_s + 1)) := hR2_int
  rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ s / 4)] at hmarkov
  have hreal := (ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ C₂ * (D_s + 1))).mp hmarkov
  linarith

/-- Step 3a (Case B, derived from IVT + MVT + `GoodSubmeasure` + interval partition):
if `τ G_s ≥ 1 / 2` where `G_s = {x ∈ [a, b] | |f x| ≤ e^{-s/2} ∧ e^{-s/4} ≤ |g x|}`,
`P : Finset ℝ` is the finite removed set of poles and solutions to `g = ± e^{-s/4}`
with `(P.card : ℝ) + 1 ≤ (2 C₂ + 2) * (D_s + 1)`, and `τ` satisfies the `L`-potential
bound on `ℝ`, then `(1 : ℝ) / 2 ≤ (2 * C₂ + 2) * (D_s + 1) * (8 * L / s)`. -/
theorem step3a_caseB_from_intervals (τ : Measure ℝ) {a b s C₂ L D_s : ℝ}
    (hs : 0 < s) (hs8 : s / 8 ≤ s / 4 - Real.log 2)
    (hL : 0 ≤ L) (_hC₂ : 0 ≤ C₂) (_hDs : 0 ≤ D_s)
    {f g : ℝ → ℝ} (P : Finset ℝ)
    (hP_card : (P.card : ℝ) + 1 ≤ (2 * C₂ + 2) * (D_s + 1))
    -- `τ` satisfies the `GoodSubmeasure` potential bound everywhere on `ℝ`:
    (hpot : ∀ z : ℝ, ∫⁻ w : ℝ, GoodSubmeasure.logNegE ‖(z : ℂ) - (w : ℂ)‖ ∂τ ≤ ENNReal.ofReal L)
    -- On every open subinterval `(u, v) ⊆ [a, b] \ P`, `f` is `C^1` with `f' = g` avoiding `± e^{-s/4}`:
    (hf_reg : ∀ u v : ℝ, a ≤ u → v ≤ b → (∀ q ∈ P, q ∉ Set.Ioo u v) →
      ContinuousOn f (Set.Ioo u v) ∧ ContinuousOn g (Set.Ioo u v) ∧
      (∀ t ∈ Set.Ioo u v, HasDerivAt f (g t) t) ∧
      (∀ t ∈ Set.Ioo u v, g t ≠ Real.exp (-s / 4) ∧ g t ≠ -Real.exp (-s / 4)))
    (hGs_mass : ENNReal.ofReal (1 / 2) ≤
      τ {x ∈ Set.Icc a b | |f x| ≤ Real.exp (-s / 2) ∧ Real.exp (-s / 4) ≤ |g x|}) :
    (1 : ℝ) / 2 ≤ (2 * C₂ + 2) * (D_s + 1) * (8 * L / s) := by
  set G := {x ∈ Set.Icc a b | |f x| ≤ Real.exp (-s / 2) ∧ Real.exp (-s / 4) ≤ |g x|}
  have hnull : ∀ x : ℝ, τ {x} = 0 := fun x =>
    tau_singleton_zero_of_potential_bound τ x (hpot x)
  have hbound : ∀ u v : ℝ, a ≤ u → v ≤ b → (∀ q ∈ P, q ∉ Set.Ioo u v) →
      τ (G ∩ Set.Ioo u v) ≤ ENNReal.ofReal (8 * L / s) := by
    intro u v hau hvb hdisj
    by_cases hne : (G ∩ Set.Ioo u v).Nonempty
    · obtain ⟨x₀, hx₀G, hx₀uv⟩ := hne
      obtain ⟨hf_cont, hg_cont, hf_deriv, hg_avoid⟩ := hf_reg u v hau hvb hdisj
      -- By IVT, `|g t| ≥ exp(-s / 4)` on all of `(u, v)`!
      have hg_lower : ∀ t ∈ Set.Ioo u v, Real.exp (-s / 4) ≤ |g t| :=
        ivt_abs_ge_on_open_interval (Real.exp_pos _) hg_cont hg_avoid hx₀uv hx₀G.2.2
      -- By MVT on `[min x₀ w, max x₀ w] ⊆ (u, v)`, `|w - x₀| ≤ 2 exp(-s / 4)` for all `w ∈ G ∩ (u, v)`!
      have hdiam : ∀ w ∈ G ∩ Set.Ioo u v, |w - x₀| ≤ 2 * Real.exp (-s / 4) := by
        intro w ⟨hwG, hwuv⟩
        rcases lt_trichotomy w x₀ with hlt | rfl | hgt
        · have hsub : Set.Icc w x₀ ⊆ Set.Ioo u v := fun t ht =>
            ⟨lt_of_lt_of_le hwuv.1 ht.1, lt_of_le_of_lt ht.2 hx₀uv.2⟩
          -- Direct MVT on `[w, x₀]` via `exists_hasDerivAt_eq_slope`:
          obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f g hlt (hf_cont.mono hsub)
            (fun t ht => hf_deriv t (hsub ⟨le_of_lt ht.1, le_of_lt ht.2⟩))
          have hgc : Real.exp (-s / 4) ≤ |g c| := hg_lower c (hsub ⟨le_of_lt hc.1, le_of_lt hc.2⟩)
          have hpos : 0 < x₀ - w := sub_pos.mpr hlt
          have hdiff : |f x₀ - f w| ≤ 2 * Real.exp (-s / 2) := by
            calc |f x₀ - f w| ≤ |f x₀| + |f w| := abs_sub _ _
              _ ≤ Real.exp (-s / 2) + Real.exp (-s / 2) := add_le_add hx₀G.2.1 hwG.2.1
              _ = 2 * Real.exp (-s / 2) := by ring
          have hprod : Real.exp (-s / 4) * (x₀ - w) ≤ 2 * Real.exp (-s / 2) := by
            have habs : |g c| * (x₀ - w) = |f x₀ - f w| := by
              rw [hslope, abs_div, abs_of_pos hpos, div_mul_cancel₀ _ (ne_of_gt hpos)]
            calc Real.exp (-s / 4) * (x₀ - w) ≤ |g c| * (x₀ - w) :=
                  mul_le_mul_of_nonneg_right hgc (le_of_lt hpos)
              _ = |f x₀ - f w| := habs
              _ ≤ 2 * Real.exp (-s / 2) := hdiff
          have hexp : Real.exp (-s / 2) = Real.exp (-s / 4) * Real.exp (-s / 4) := by
            rw [← Real.exp_add]; ring_nf
          rw [hexp] at hprod
          have hexp_pos : 0 < Real.exp (-s / 4) := Real.exp_pos _
          rw [abs_sub_comm, abs_of_pos hpos]
          nlinarith
        · rw [sub_self, abs_zero]; positivity
        · have hsub : Set.Icc x₀ w ⊆ Set.Ioo u v := fun t ht =>
            ⟨lt_of_lt_of_le hx₀uv.1 ht.1, lt_of_le_of_lt ht.2 hwuv.2⟩
          obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f g hgt (hf_cont.mono hsub)
            (fun t ht => hf_deriv t (hsub ⟨le_of_lt ht.1, le_of_lt ht.2⟩))
          have hgc : Real.exp (-s / 4) ≤ |g c| := hg_lower c (hsub ⟨le_of_lt hc.1, le_of_lt hc.2⟩)
          have hpos : 0 < w - x₀ := sub_pos.mpr hgt
          have hdiff : |f w - f x₀| ≤ 2 * Real.exp (-s / 2) := by
            calc |f w - f x₀| ≤ |f w| + |f x₀| := abs_sub _ _
              _ ≤ Real.exp (-s / 2) + Real.exp (-s / 2) := add_le_add hwG.2.1 hx₀G.2.1
              _ = 2 * Real.exp (-s / 2) := by ring
          have hprod : Real.exp (-s / 4) * (w - x₀) ≤ 2 * Real.exp (-s / 2) := by
            have habs : |g c| * (w - x₀) = |f w - f x₀| := by
              rw [hslope, abs_div, abs_of_pos hpos, div_mul_cancel₀ _ (ne_of_gt hpos)]
            calc Real.exp (-s / 4) * (w - x₀) ≤ |g c| * (w - x₀) :=
                  mul_le_mul_of_nonneg_right hgc (le_of_lt hpos)
              _ = |f w - f x₀| := habs
              _ ≤ 2 * Real.exp (-s / 2) := hdiff
          have hexp : Real.exp (-s / 2) = Real.exp (-s / 4) * Real.exp (-s / 4) := by
            rw [← Real.exp_add]; ring_nf
          rw [hexp] at hprod
          have hexp_pos : 0 < Real.exp (-s / 4) := Real.exp_pos _
          rw [abs_of_pos hpos]
          nlinarith
      exact Theorem42.step3a_tau_ball_mass τ hL hs hs8 (G ∩ Set.Ioo u v) hdiam (hpot x₀)
    · rw [Set.not_nonempty_iff_eq_empty.mp hne, measure_empty]
      exact zero_le
  have hpart := interval_partition_measure_aux τ hnull P.card G P a b rfl
    (fun _ hx => hx.1) hbound
  have hle_enn : ENNReal.ofReal (1 / 2) ≤
      ENNReal.ofReal (((P.card : ℝ) + 1) * (8 * L / s)) := by
    have hnat : ((P.card + 1 : ℕ) : ℝ≥0∞) = ENNReal.ofReal ((P.card : ℝ) + 1) := by
      rw [ENNReal.ofReal_add (Nat.cast_nonneg _) zero_le_one, ENNReal.ofReal_natCast,
          ENNReal.ofReal_one]
      push_cast; rfl
    calc ENNReal.ofReal (1 / 2) ≤ τ G := hGs_mass
      _ ≤ ((P.card + 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (8 * L / s) := hpart
      _ = ENNReal.ofReal ((P.card : ℝ) + 1) * ENNReal.ofReal (8 * L / s) := by rw [hnat]
      _ = ENNReal.ofReal (((P.card : ℝ) + 1) * (8 * L / s)) :=
          (ENNReal.ofReal_mul (by positivity)).symm
  have hreal := (ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ ((P.card : ℝ) + 1) * (8 * L / s))).mp hle_enn
  calc (1 : ℝ) / 2 ≤ ((P.card : ℝ) + 1) * (8 * L / s) := hreal
    _ ≤ ((2 * C₂ + 2) * (D_s + 1)) * (8 * L / s) :=
        mul_le_mul_of_nonneg_right hP_card (by positivity)

/-- Complete derivation of the `hstep3a` disjunction directly from raw (R2)
and `GoodSubmeasure` hypotheses (zero intermediate `hstep3a` assumption!). -/
theorem step3a_derive_from_raw_R2 (τ : Measure ℝ) {a b s C₂ L D_s : ℝ}
    (hs : 0 < s) (hs8 : s / 8 ≤ s / 4 - Real.log 2)
    (hL : 0 ≤ L) (hC₂ : 0 ≤ C₂) (hDs : 0 ≤ D_s)
    {f g : ℝ → ℝ} (hg_meas : Measurable g) (P : Finset ℝ)
    (hτ_Icc : τ (Set.Icc a b) = 1)
    (hfs_tail : τ {x ∈ Set.Icc a b | Real.exp (-s / 2) < |f x|} ≤ ENNReal.ofReal (1 / 4))
    (hR2_int : ∫⁻ x in Set.Icc a b, GoodSubmeasure.logNegE |g x| ∂τ ≤
      ENNReal.ofReal (C₂ * (D_s + 1)))
    (hP_card : (P.card : ℝ) + 1 ≤ (2 * C₂ + 2) * (D_s + 1))
    (hpot : ∀ z : ℝ, ∫⁻ w : ℝ, GoodSubmeasure.logNegE ‖(z : ℂ) - (w : ℂ)‖ ∂τ ≤ ENNReal.ofReal L)
    (hf_reg : ∀ u v : ℝ, a ≤ u → v ≤ b → (∀ q ∈ P, q ∉ Set.Ioo u v) →
      ContinuousOn f (Set.Ioo u v) ∧ ContinuousOn g (Set.Ioo u v) ∧
      (∀ t ∈ Set.Ioo u v, HasDerivAt f (g t) t) ∧
      (∀ t ∈ Set.Ioo u v, g t ≠ Real.exp (-s / 4) ∧ g t ≠ -Real.exp (-s / 4))) :
    ((s / 4) / 4 ≤ C₂ * (D_s + 1)) ∨
    ((1 : ℝ) / 2 ≤ (2 * C₂ + 2) * (D_s + 1) * (8 * L / s)) := by
  by_cases hA : ENNReal.ofReal (1 / 4) ≤ τ {x ∈ Set.Icc a b | |g x| < Real.exp (-s / 4)}
  · exact Or.inl (step3a_caseA_from_markov τ hs hC₂ hDs hg_meas hR2_int hA)
  · right
    push Not at hA
    -- Derive `ENNReal.ofReal (1 / 2) ≤ τ G_s` from `τ [a, b] = 1`, `τ(|f| > e^{-s/2}) ≤ 1/4`, `τ(|g| < e^{-s/4}) < 1/4`
    set G := {x ∈ Set.Icc a b | |f x| ≤ Real.exp (-s / 2) ∧ Real.exp (-s / 4) ≤ |g x|}
    have hcover : Set.Icc a b ⊆ G ∪ ({x ∈ Set.Icc a b | Real.exp (-s / 2) < |f x|} ∪
        {x ∈ Set.Icc a b | |g x| < Real.exp (-s / 4)}) := by
      intro x hx
      by_cases hf : Real.exp (-s / 2) < |f x|
      · exact Or.inr (Or.inl ⟨hx, hf⟩)
      · by_cases hg : |g x| < Real.exp (-s / 4)
        · exact Or.inr (Or.inr ⟨hx, hg⟩)
        · exact Or.inl ⟨hx, not_lt.mp hf, not_lt.mp hg⟩
    have h1le : (1 : ℝ≥0∞) ≤ τ G + ENNReal.ofReal (1 / 2) := by
      have hhalf : ENNReal.ofReal (1 / 4) + ENNReal.ofReal (1 / 4) = ENNReal.ofReal (1 / 2) := by
        rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
      calc (1 : ℝ≥0∞) = τ (Set.Icc a b) := hτ_Icc.symm
        _ ≤ τ (G ∪ ({x ∈ Set.Icc a b | Real.exp (-s / 2) < |f x|} ∪
              {x ∈ Set.Icc a b | |g x| < Real.exp (-s / 4)})) := measure_mono hcover
        _ ≤ τ G + τ ({x ∈ Set.Icc a b | Real.exp (-s / 2) < |f x|} ∪
              {x ∈ Set.Icc a b | |g x| < Real.exp (-s / 4)}) := measure_union_le _ _
        _ ≤ τ G + (τ {x ∈ Set.Icc a b | Real.exp (-s / 2) < |f x|} +
              τ {x ∈ Set.Icc a b | |g x| < Real.exp (-s / 4)}) := by
            gcongr; exact measure_union_le _ _
        _ ≤ τ G + (ENNReal.ofReal (1 / 4) + ENNReal.ofReal (1 / 4)) :=
            add_le_add le_rfl (add_le_add hfs_tail (le_of_lt hA))
        _ = τ G + ENNReal.ofReal (1 / 2) := by rw [hhalf]
    have hGs_mass : ENNReal.ofReal (1 / 2) ≤ τ G := by
      have h1 : (1 : ℝ≥0∞) = ENNReal.ofReal (1 / 2) + ENNReal.ofReal (1 / 2) := by
        rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
      rw [h1] at h1le
      exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).mp (by rwa [add_comm] at h1le)
    exact step3a_caseB_from_intervals τ hs hs8 hL hC₂ hDs P hP_card hpot hf_reg hGs_mass

#print axioms tau_singleton_zero_of_potential_bound
#print axioms ivt_abs_ge_on_open_interval
#print axioms interval_partition_measure_aux
#print axioms step3a_caseA_from_markov
#print axioms step3a_caseB_from_intervals
#print axioms step3a_derive_from_raw_R2

/-- Step 1 `L¹(τ)` truncation-error bound (eq. (4.6) of Paper 5):
from `f_s = Δ + S_s` with `Δ ≥ 0`, `S_s + D_s^{reg} ≥ -M_s log(1/r)`, `D_s^{reg} ≥ 0`,
`τ ≤ 2 μ` (from `GoodSubmeasure`), signed Bochner integral `∫ (Δ + S_s) dμ ≤ ε`, and
`∫ D_s^{reg} dμ ≤ intDreg`, proves
`∫⁻ x in [a, b], ofReal |f_s x| ∂τ ≤ ofReal (2 * ε + 4 * M_s * log(1/r) + 4 * intDreg)`. -/
theorem step1_fs_L1_bound (μ τ : Measure ℝ) {a b M_s logInvR ε intDreg : ℝ}
    (hMs : 0 ≤ M_s) (hlog : 0 ≤ logInvR) (hε : 0 ≤ ε) (hDreg : 0 ≤ intDreg)
    (hτ_le : τ ≤ (2 : ℝ≥0∞) • μ)
    (hμ_prob : μ Set.univ = 1)
    {f_s Δ S_s D_reg : ℝ → ℝ}
    (hf_eq : ∀ x, f_s x = Δ x + S_s x)
    (hΔ_nn : ∀ x, 0 ≤ Δ x)
    (hD_nn : ∀ x, 0 ≤ D_reg x)
    (hS_lower : ∀ x, -(M_s * logInvR) ≤ S_s x + D_reg x)
    (hf_int_able : Integrable (fun x => Δ x + S_s x) μ)
    (hD_int_able : Integrable D_reg μ)
    (hf_int : ∫ x, (Δ x + S_s x) ∂μ ≤ ε)
    (hD_int : ∫ x, D_reg x ∂μ ≤ intDreg) :
    ∫⁻ x in Set.Icc a b, ENNReal.ofReal |f_s x| ∂τ ≤
      ENNReal.ofReal (2 * ε + 4 * M_s * logInvR + 4 * intDreg) := by
  have : IsProbabilityMeasure μ := ⟨hμ_prob⟩
  have habs : ∀ x, |f_s x| ≤ (Δ x + S_s x) + 2 * M_s * logInvR + 2 * D_reg x := by
    intro x
    rw [hf_eq x]
    have h1 := hΔ_nn x
    have h2 := hD_nn x
    have h3 := hS_lower x
    rcases le_or_gt 0 (Δ x + S_s x) with hpos | hneg
    · rw [abs_of_nonneg hpos]; nlinarith
    · rw [abs_of_neg hneg]; nlinarith
  have hf_abs_int : Integrable (fun x => |f_s x|) μ :=
    (hf_int_able.congr (Filter.Eventually.of_forall fun x => (hf_eq x).symm)).abs
  have hg_int : Integrable (fun x => (Δ x + S_s x) + 2 * M_s * logInvR + 2 * D_reg x) μ :=
    (hf_int_able.add (integrable_const (2 * M_s * logInvR))).add (hD_int_able.const_mul 2)
  have hadd1 : (∫ x, (Δ x + S_s x + 2 * M_s * logInvR + 2 * D_reg x) ∂μ) =
      (∫ x, (Δ x + S_s x + 2 * M_s * logInvR) ∂μ) + ∫ x, (2 * D_reg x) ∂μ :=
    integral_add (hf_int_able.add (integrable_const _)) (hD_int_able.const_mul 2)
  have hadd2 : (∫ x, (Δ x + S_s x + 2 * M_s * logInvR) ∂μ) =
      (∫ x, (Δ x + S_s x) ∂μ) + ∫ _x, (2 * M_s * logInvR) ∂μ :=
    integral_add hf_int_able (integrable_const _)
  have hbochner : ∫ x, |f_s x| ∂μ ≤ ε + 2 * M_s * logInvR + 2 * intDreg := by
    calc ∫ x, |f_s x| ∂μ
        ≤ ∫ x, ((Δ x + S_s x) + 2 * M_s * logInvR + 2 * D_reg x) ∂μ :=
          integral_mono hf_abs_int hg_int habs
      _ = (∫ x, (Δ x + S_s x) ∂μ + ∫ _x, (2 * M_s * logInvR) ∂μ) + ∫ x, (2 * D_reg x) ∂μ := by
          rw [hadd1, hadd2]
      _ = (∫ x, (Δ x + S_s x) ∂μ + 2 * M_s * logInvR) + 2 * ∫ x, D_reg x ∂μ := by
          rw [integral_const, probReal_univ, one_smul, integral_const_mul]
      _ ≤ ε + 2 * M_s * logInvR + 2 * intDreg := by
          have _ := hMs; have _ := hlog; have _ := hε; have _ := hDreg
          linarith
  have hμ_bound : ∫⁻ x, ENNReal.ofReal |f_s x| ∂μ ≤
      ENNReal.ofReal (ε + 2 * M_s * logInvR + 2 * intDreg) := by
    rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hf_abs_int
        (Filter.Eventually.of_forall fun x => abs_nonneg (f_s x))]
    exact ENNReal.ofReal_le_ofReal hbochner
  calc ∫⁻ x in Set.Icc a b, ENNReal.ofReal |f_s x| ∂τ
      ≤ ∫⁻ x, ENNReal.ofReal |f_s x| ∂τ := setLIntegral_le_lintegral _ _
    _ ≤ ∫⁻ x, ENNReal.ofReal |f_s x| ∂((2 : ℝ≥0∞) • μ) := lintegral_mono' hτ_le le_rfl
    _ = (2 : ℝ≥0∞) * ∫⁻ x, ENNReal.ofReal |f_s x| ∂μ := lintegral_smul_measure _ _
    _ ≤ (2 : ℝ≥0∞) * ENNReal.ofReal (ε + 2 * M_s * logInvR + 2 * intDreg) :=
          mul_le_mul_of_nonneg_left hμ_bound zero_le
    _ = ENNReal.ofReal (2 * ε + 4 * M_s * logInvR + 4 * intDreg) := by
          have h2eq : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
          rw [h2eq, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
          congr 1; ring

/-- Step 1 Markov derivation of `hfs_tail`:
from `∫⁻ x in [a, b], ofReal |f_s x| ∂τ ≤ ofReal B_L1` and `B_L1 ≤ (1/4) e^{-s/2}`,
directly proves `τ {x ∈ [a, b] | e^{-s/2} < |f_s x|} ≤ ofReal (1 / 4)`,
completely eliminating `hfs_tail` as an external assumption. -/
theorem step1_hfs_tail_from_markov (τ : Measure ℝ) {a b s B_L1 : ℝ}
    {f_s : ℝ → ℝ} (hf_meas : Measurable f_s)
    (hL1 : ∫⁻ x in Set.Icc a b, ENNReal.ofReal |f_s x| ∂τ ≤ ENNReal.ofReal B_L1)
    (hsmall : B_L1 ≤ (1 / 4) * Real.exp (-s / 2)) :
    τ {x ∈ Set.Icc a b | Real.exp (-s / 2) < |f_s x|} ≤ ENNReal.ofReal (1 / 4) := by
  have hmeas_abs : Measurable (fun x : ℝ => ENNReal.ofReal |f_s x|) :=
    ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp hf_meas)
  have hsub : {x ∈ Set.Icc a b | Real.exp (-s / 2) < |f_s x|} ⊆
      {x ∈ Set.Icc a b | ENNReal.ofReal (Real.exp (-s / 2)) ≤ ENNReal.ofReal |f_s x|} :=
    fun x hx => ⟨hx.1, ENNReal.ofReal_le_ofReal (le_of_lt hx.2)⟩
  have hmarkov : ENNReal.ofReal (Real.exp (-s / 2)) *
      τ {x ∈ Set.Icc a b | Real.exp (-s / 2) < |f_s x|} ≤
      ENNReal.ofReal (Real.exp (-s / 2)) * ENNReal.ofReal (1 / 4) := by
    calc ENNReal.ofReal (Real.exp (-s / 2)) * τ {x ∈ Set.Icc a b | Real.exp (-s / 2) < |f_s x|}
        ≤ ENNReal.ofReal (Real.exp (-s / 2)) *
            (τ.restrict (Set.Icc a b)) {x | ENNReal.ofReal (Real.exp (-s / 2)) ≤ ENNReal.ofReal |f_s x|} := by
          refine mul_le_mul_of_nonneg_left ?_ zero_le
          rw [Measure.restrict_apply' measurableSet_Icc]
          have heq : {x | ENNReal.ofReal (Real.exp (-s / 2)) ≤ ENNReal.ofReal |f_s x|} ∩ Set.Icc a b =
              {x ∈ Set.Icc a b | ENNReal.ofReal (Real.exp (-s / 2)) ≤ ENNReal.ofReal |f_s x|} := by
            ext x; simp [and_comm]
          rw [heq]
          exact measure_mono hsub
      _ ≤ ∫⁻ x in Set.Icc a b, ENNReal.ofReal |f_s x| ∂τ :=
          mul_meas_ge_le_lintegral₀ hmeas_abs.aemeasurable _
      _ ≤ ENNReal.ofReal B_L1 := hL1
      _ ≤ ENNReal.ofReal ((1 / 4) * Real.exp (-s / 2)) := ENNReal.ofReal_le_ofReal hsmall
      _ = ENNReal.ofReal (Real.exp (-s / 2)) * ENNReal.ofReal (1 / 4) := by
          rw [mul_comm, ENNReal.ofReal_mul (le_of_lt (Real.exp_pos _))]
  have hne0 : ENNReal.ofReal (Real.exp (-s / 2)) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
  exact (ENNReal.mul_le_mul_iff_right hne0 ENNReal.ofReal_ne_top).mp hmarkov

/-- Step 3a explicit construction of the removed finite set `P = P_poles ∪ P_pos ∪ P_neg`
and derivation of `hP_card` directly from raw (R2) level-set multiplicity bounds
`#P_pos ≤ C₂ (D_s + 1)`, `#P_neg ≤ C₂ (D_s + 1)`, and `#P_poles ≤ D_s`. -/
theorem step3a_P_card_from_raw_R2 {C₂ D_s : ℝ} (_hC₂ : 0 ≤ C₂) (hDs : 0 ≤ D_s)
    (P_poles P_pos P_neg : Finset ℝ)
    (hpoles : (P_poles.card : ℝ) ≤ D_s)
    (hpos : (P_pos.card : ℝ) ≤ C₂ * (D_s + 1))
    (hneg : (P_neg.card : ℝ) ≤ C₂ * (D_s + 1)) :
    (((P_poles ∪ P_pos ∪ P_neg).card : ℝ) + 1) ≤ (2 * C₂ + 2) * (D_s + 1) := by
  have hcard1 : ((P_poles ∪ P_pos ∪ P_neg).card : ℝ) ≤
      (P_poles.card : ℝ) + (P_pos.card : ℝ) + (P_neg.card : ℝ) := by
    have h1 : (P_poles ∪ P_pos ∪ P_neg).card ≤ (P_poles ∪ P_pos).card + P_neg.card :=
      Finset.card_union_le _ _
    have h2 : (P_poles ∪ P_pos).card ≤ P_poles.card + P_pos.card :=
      Finset.card_union_le _ _
    have h3 : (P_poles ∪ P_pos ∪ P_neg).card ≤ P_poles.card + P_pos.card + P_neg.card := by omega
    exact_mod_cast h3
  linarith

/-- Complete elimination of `hfs_tail`, `hP_card`, and `hstep3a` simultaneously:
derives the Step 3a disjunction directly from raw `L¹(τ)` truncation error (`step1_fs_L1_bound`),
Markov (`step1_hfs_tail_from_markov`), raw (R2) level-set counts (`step3a_P_card_from_raw_R2`),
IVT, MVT, and `GoodSubmeasure`. -/
theorem step3a_derive_fully_from_raw_R1_R2 (μ τ : Measure ℝ) {a b s C₂ L D_s M_s logInvR ε intDreg : ℝ}
    (hs : 0 < s) (hs8 : s / 8 ≤ s / 4 - Real.log 2)
    (hL : 0 ≤ L) (hC₂ : 0 ≤ C₂) (hDs : 0 ≤ D_s)
    (hMs : 0 ≤ M_s) (hlog : 0 ≤ logInvR) (hε : 0 ≤ ε) (hDreg : 0 ≤ intDreg)
    (hτ_le : τ ≤ (2 : ℝ≥0∞) • μ) (hμ_prob : μ Set.univ = 1) (hτ_Icc : τ (Set.Icc a b) = 1)
    {f g Δ S_s D_reg : ℝ → ℝ} (hf_meas : Measurable f) (hg_meas : Measurable g)
    (hf_eq : ∀ x, f x = Δ x + S_s x)
    (hΔ_nn : ∀ x, 0 ≤ Δ x) (hD_nn : ∀ x, 0 ≤ D_reg x)
    (hS_lower : ∀ x, -(M_s * logInvR) ≤ S_s x + D_reg x)
    (hf_int_able : Integrable (fun x => Δ x + S_s x) μ)
    (hD_int_able : Integrable D_reg μ)
    (hf_int : ∫ x, (Δ x + S_s x) ∂μ ≤ ε)
    (hD_int : ∫ x, D_reg x ∂μ ≤ intDreg)
    (hsmall : 2 * ε + 4 * M_s * logInvR + 4 * intDreg ≤ (1 / 4) * Real.exp (-s / 2))
    (hR2_int : ∫⁻ x in Set.Icc a b, GoodSubmeasure.logNegE |g x| ∂τ ≤
      ENNReal.ofReal (C₂ * (D_s + 1)))
    (P_poles P_pos P_neg : Finset ℝ)
    (hpoles : (P_poles.card : ℝ) ≤ D_s)
    (hpos : (P_pos.card : ℝ) ≤ C₂ * (D_s + 1))
    (hneg : (P_neg.card : ℝ) ≤ C₂ * (D_s + 1))
    (hpot : ∀ z : ℝ, ∫⁻ w : ℝ, GoodSubmeasure.logNegE ‖(z : ℂ) - (w : ℂ)‖ ∂τ ≤ ENNReal.ofReal L)
    (hf_reg : ∀ u v : ℝ, a ≤ u → v ≤ b → (∀ q ∈ P_poles ∪ P_pos ∪ P_neg, q ∉ Set.Ioo u v) →
      ContinuousOn f (Set.Ioo u v) ∧ ContinuousOn g (Set.Ioo u v) ∧
      (∀ t ∈ Set.Ioo u v, HasDerivAt f (g t) t) ∧
      (∀ t ∈ Set.Ioo u v, g t ≠ Real.exp (-s / 4) ∧ g t ≠ -Real.exp (-s / 4))) :
    ((s / 4) / 4 ≤ C₂ * (D_s + 1)) ∨
    ((1 : ℝ) / 2 ≤ (2 * C₂ + 2) * (D_s + 1) * (8 * L / s)) := by
  have hL1 := step1_fs_L1_bound μ τ (a := a) (b := b) hMs hlog hε hDreg hτ_le hμ_prob
    hf_eq hΔ_nn hD_nn hS_lower hf_int_able hD_int_able hf_int hD_int
  have hfs_tail := step1_hfs_tail_from_markov τ hf_meas hL1 hsmall
  have hP_card := step3a_P_card_from_raw_R2 hC₂ hDs P_poles P_pos P_neg hpoles hpos hneg
  exact step3a_derive_from_raw_R2 τ hs hs8 hL hC₂ hDs hg_meas (P_poles ∪ P_pos ∪ P_neg)
    hτ_Icc hfs_tail hR2_int hP_card hpot hf_reg

#print axioms step1_fs_L1_bound
#print axioms step1_hfs_tail_from_markov
#print axioms step3a_P_card_from_raw_R2
#print axioms step3a_derive_fully_from_raw_R1_R2

end Theorem42IntervalSplit
