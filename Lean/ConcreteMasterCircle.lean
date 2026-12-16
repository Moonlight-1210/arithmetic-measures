import WeightedEnergy
import TraceEmbedding
import MasterCircle
import Paper5Chain

/-!
# Concrete `Measure ℝ` / `Measure ℂ` Instantiation of Proposition 3.1 (`MasterCircle`)

Directly wires the repository's existing concrete `MeasureTheory` logarithmic
energy framework (`LogMixture.weighted`, `TraceEmbedding.emb`,
`TraceEmbedding.emb_energy`) into `MasterCircle.circle_self_energy_bound` and
`MasterCircle.master_circle_inequality`, eliminating the abstract real-number
hypotheses `hdiff_nonneg`, `hdiff_expand`, and `hself` in favor of actual
`Measure ℝ` / `Measure ℂ` objects.
-/

namespace ConcreteMasterCircle

open MeasureTheory Real Finset
open scoped Classical

/-- Concrete `Measure ℝ` Proposition 3.1 (`prop:master`, equation (3.2)):
given a probability measure `μ : Measure ℝ` with `TraceGood.finiteLog μ` and
finite logarithmic moment on `ℂ` (`LogKernel.d`), and finite diffuse block
measures `f i : Measure ℂ` of masses `d i = (f i).real Set.univ` satisfying the
pairwise separation inequalities (1.1)–(1.2), directly derives
`M² * (TraceEmbedding.energy μ + 2 H) ≤ 2 M ∑ w_i intHr_i + ∑ w_i² d_i log(1 / r_i)`
by combining `LogMixture.weighted`, `TraceEmbedding.emb_energy`,
`MasterCircle.circle_self_energy_bound`, and `MasterCircle.master_circle_inequality`. -/
theorem concrete_master_circle_inequality {ι : Type*} [DecidableEq ι] (S : Finset ι)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass (TraceEmbedding.emb μ)]
    (hμ_tail : Integrable (fun x => Real.log (LogKernel.d x)) (TraceEmbedding.emb μ))
    (hμ_good : TraceGood.finiteLog μ)
    (w ℓ r intHr : ι → ℝ) (f : ι → Measure ℂ) {H : ℝ}
    (hw : ∀ i ∈ S, 0 ≤ w i)
    (hr : ∀ i ∈ S, 0 < r i)
    (hf : ∀ i ∈ S, IsFiniteMeasure (f i))
    (hd : ∀ i ∈ S, NullSingletonClass (f i))
    (ht : ∀ i ∈ S, Integrable (fun x => Real.log (LogKernel.d x)) (f i))
    (hm : ∀ i ∈ S, LogKernel.good (TraceEmbedding.emb μ) (f i))
    (hb : ∀ i ∈ S, ∀ j ∈ S, LogKernel.good (f i) (f j))
    -- Separation axioms (1.1)–(1.2) on the block circle energies `LogKernel.energy (f i) (f j)`:
    (hoff : ∀ i ∈ S, ∀ j ∈ S, i ≠ j →
      -((f j).real Set.univ * ℓ i + (f i).real Set.univ * ℓ j) ≤ LogKernel.energy (f i) (f j))
    (hdiag : ∀ i ∈ S,
      -2 * (f i).real Set.univ * ℓ i + (f i).real Set.univ * Real.log (r i) ≤
        LogKernel.energy (f i) (f i))
    -- Fubini identity `I(μ, σ) + B = ∑ w_i intHr_i - H M`:
    (hfubini :
      (∑ i ∈ S, w i * LogKernel.energy (TraceEmbedding.emb μ) (f i)) +
        (∑ j ∈ S, w j * ℓ j) =
      (∑ i ∈ S, w i * intHr i) - H * (∑ i ∈ S, w i * (f i).real Set.univ)) :
    let d : ι → ℝ := fun i => (f i).real Set.univ
    let M : ℝ := ∑ i ∈ S, w i * d i
    M ^ 2 * (TraceEmbedding.energy μ + 2 * H) ≤
      2 * M * (∑ i ∈ S, w i * intHr i) +
        ∑ i ∈ S, w i ^ 2 * d i * Real.log (1 / r i) := by
  intro d M
  have hM_nonneg : 0 ≤ M := Finset.sum_nonneg fun i hi =>
    mul_nonneg (hw i hi) measureReal_nonneg
  -- Step 1: Negative definiteness `-I(M μ - σ) ≥ 0` directly from `LogMixture.weighted`!
  have hweighted := LogMixture.weighted (TraceEmbedding.emb μ) hμ_tail
    (TraceEmbedding.emb_good hμ_good) hw hf hd ht hm hb (M := M) rfl
  rw [TraceEmbedding.emb_energy μ] at hweighted
  set I_cross := ∑ i ∈ S, w i * LogKernel.energy (TraceEmbedding.emb μ) (f i)
  set I_σ := ∑ i ∈ S, ∑ j ∈ S, w i * w j * LogKernel.energy (f i) (f j)
  set I_diff := 2 * M * I_cross - M ^ 2 * TraceEmbedding.energy μ - I_σ
  have hdiff_nonneg : 0 ≤ I_diff := by dsimp only [I_diff]; linarith
  -- Step 2: Circle self-energy bound (3.1) directly from `MasterCircle.circle_self_energy_bound`!
  have hself := MasterCircle.circle_self_energy_bound S w d ℓ r
    (fun i j => LogKernel.energy (f i) (f j)) hw hr hoff hdiag
  -- Step 3: Exact cancellation of `-2 H M²` via `MasterCircle.master_circle_inequality`!
  have hmaster := MasterCircle.master_circle_inequality S w d r intHr
    (M := M) (B := ∑ j ∈ S, w j * ℓ j) (H := H)
    (I_μ := TraceEmbedding.energy μ) (I_σ := I_σ) (I_cross := I_cross) (I_diff := I_diff)
    hM_nonneg hdiff_nonneg rfl hself hfubini
  linarith [hmaster.1, hmaster.2]

#print axioms concrete_master_circle_inequality

/-- Full end-to-end concrete `Measure ℝ` / `Measure ℂ` Theorem 4.2:
combines the original repository's `LogMixture.weighted` and `TraceEmbedding.emb_energy`
with `MasterCircle.circle_self_energy_bound` and `Paper5Chain.chain_theorem_4_2_raw_R1_R2`
(`Theorem42IntervalSplit` + `Theorem42` + `UnifiedEngine`) to prove the Theorem 4.2
shifted-energy upper bound on a concrete probability measure `μ : Measure ℝ` with
ZERO abstract energy interfaces (`hdiff_nonneg`, `hdiff_expand`, `hself`) and
ZERO intermediate engine assumptions (`hLower`, `hUpper`, `hstep2`, `hstep3a`). -/
theorem concrete_theorem_4_2_raw_R1_R2 {ι : Type*} [DecidableEq ι] (A : Finset ι)
    (μ τ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass (TraceEmbedding.emb μ)]
    (hμ_tail : Integrable (fun x => Real.log (LogKernel.d x)) (TraceEmbedding.emb μ))
    (hμ_good : TraceGood.finiteLog μ)
    {a_lo b_hi : ℝ}
    (a ℓ intHr : ι → ℝ) (f_blk : ι → Measure ℂ)
    {r₀ β T C₀ C₁ C₂ L deltaT H : ℝ} {K : ℕ}
    (hK : 0 < K) (hT : 2 ≤ T)
    (hT8 : ∀ k : Fin K, ((2 : ℝ) ^ (k : ℕ) * T) / 8 ≤ ((2 : ℝ) ^ (k : ℕ) * T) / 4 - Real.log 2)
    (hr₀0 : 0 < r₀) (hr₀1 : r₀ ≤ Real.exp (-1)) (hβ : 0 < β)
    (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁) (hC₂ : 0 < C₂) (hL : 0 < L)
    (hdeltaT : deltaT ≤ Real.exp (-4 * T ^ 2))
    (hE : 0 < TraceEmbedding.energy μ + 2 * H)
    (ha_pos : ∀ i ∈ A, 0 < a i)
    (hd_ge1 : ∀ i ∈ A, 1 ≤ (f_blk i).real Set.univ)
    (ht_le : ∀ i ∈ A, Theorem42.tVal (a i) ≤ T ^ 2)
    (hbudget : ∑ i ∈ A, a i * (f_blk i).real Set.univ ≤ C₀)
    -- Concrete `Measure ℂ` regularity and separation (1.1)–(1.2) on the block measures `f_blk`:
    (hf : ∀ i ∈ A, IsFiniteMeasure (f_blk i))
    (hd : ∀ i ∈ A, NullSingletonClass (f_blk i))
    (ht : ∀ i ∈ A, Integrable (fun x => Real.log (LogKernel.d x)) (f_blk i))
    (hm : ∀ i ∈ A, LogKernel.good (TraceEmbedding.emb μ) (f_blk i))
    (hb : ∀ i ∈ A, ∀ j ∈ A, LogKernel.good (f_blk i) (f_blk j))
    (hoff : ∀ i ∈ A, ∀ j ∈ A, i ≠ j →
      -((f_blk j).real Set.univ * ℓ i + (f_blk i).real Set.univ * ℓ j) ≤
        LogKernel.energy (f_blk i) (f_blk j))
    (hdiag : ∀ i ∈ A,
      -2 * (f_blk i).real Set.univ * ℓ i +
        (f_blk i).real Set.univ * Real.log (r₀ * Real.exp (-2 * Theorem42.tVal (a i) / β)) ≤
        LogKernel.energy (f_blk i) (f_blk i))
    -- Fubini identity on `μ` and `f_blk` with weights `w_i = (log(1/r₀) + 2 t_i / β)⁻¹`:
    (hfubini :
      (∑ i ∈ A, (Real.log (1 / r₀) + 2 * Theorem42.tVal (a i) / β)⁻¹ *
          LogKernel.energy (TraceEmbedding.emb μ) (f_blk i)) +
        (∑ j ∈ A, (Real.log (1 / r₀) + 2 * Theorem42.tVal (a j) / β)⁻¹ * ℓ j) =
      (∑ i ∈ A, (Real.log (1 / r₀) + 2 * Theorem42.tVal (a i) / β)⁻¹ * intHr i) -
        H * (∑ i ∈ A, (Real.log (1 / r₀) + 2 * Theorem42.tVal (a i) / β)⁻¹ *
          (f_blk i).real Set.univ))
    -- (R1) on singletons `{i}` at `r_i = r₀ e^{-2 t_i / β}`:
    (hR1_single : ∀ i ∈ A,
      a i * intHr i ≤ deltaT + C₁ * (r₀ * Real.exp (-2 * Theorem42.tVal (a i) / β)) ^ β)
    -- Raw `GoodSubmeasure` potential bound & (R2) hypotheses at each dyadic scale `s_k = 2^k T`:
    (hτ_Icc : τ (Set.Icc a_lo b_hi) = 1)
    (hpot : ∀ z : ℝ, ∫⁻ w : ℝ, GoodSubmeasure.logNegE ‖(z : ℂ) - (w : ℂ)‖ ∂τ ≤ ENNReal.ofReal L)
    (f g : Fin K → ℝ → ℝ) (P : Fin K → Finset ℝ)
    (hg_meas : ∀ k : Fin K, Measurable (g k))
    (hfs_tail : ∀ k : Fin K,
      τ {x ∈ Set.Icc a_lo b_hi | Real.exp (-((2 : ℝ) ^ (k : ℕ) * T) / 2) < |f k x|} ≤
        ENNReal.ofReal (1 / 4))
    (hR2_int : ∀ k : Fin K,
      ∫⁻ x in Set.Icc a_lo b_hi, GoodSubmeasure.logNegE |g k x| ∂τ ≤
        ENNReal.ofReal (C₂ *
          ((∑ i ∈ A.filter (fun i => Theorem42.tVal (a i) ≤ (2 : ℝ) ^ (k : ℕ) * T),
              (f_blk i).real Set.univ) + 1)))
    (hP_card : ∀ k : Fin K,
      ((P k).card : ℝ) + 1 ≤
        (2 * C₂ + 2) *
          ((∑ i ∈ A.filter (fun i => Theorem42.tVal (a i) ≤ (2 : ℝ) ^ (k : ℕ) * T),
              (f_blk i).real Set.univ) + 1))
    (hf_reg : ∀ k : Fin K, ∀ u v : ℝ, a_lo ≤ u → v ≤ b_hi → (∀ q ∈ P k, q ∉ Set.Ioo u v) →
      ContinuousOn (f k) (Set.Ioo u v) ∧ ContinuousOn (g k) (Set.Ioo u v) ∧
      (∀ t ∈ Set.Ioo u v, HasDerivAt (f k) (g k t) t) ∧
      (∀ t ∈ Set.Ioo u v,
        g k t ≠ Real.exp (-((2 : ℝ) ^ (k : ℕ) * T) / 4) ∧
        g k t ≠ -Real.exp (-((2 : ℝ) ^ (k : ℕ) * T) / 4)))
    (hT_large : 2 ≤ min (1 / (16 * C₂)) (1 / (32 * L * (C₂ + 1))) * T) :
    TraceEmbedding.energy μ + 2 * H ≤
      (8 * (max (Real.log (1 / r₀)) (2 / β) * (2 * (1 + C₁) * C₀ + 1))) /
        (min (1 / (16 * C₂)) (1 / (32 * L * (C₂ + 1))) * (K : ℝ)) := by
  let w : ι → ℝ := fun i => (Real.log (1 / r₀) + 2 * Theorem42.tVal (a i) / β)⁻¹
  let d : ι → ℝ := fun i => (f_blk i).real Set.univ
  let r : ι → ℝ := fun i => r₀ * Real.exp (-2 * Theorem42.tVal (a i) / β)
  have hlog_ge1 : 1 ≤ Real.log (1 / r₀) := by
    have h1 : Real.exp 1 ≤ 1 / r₀ := by
      rw [le_div_iff₀ hr₀0]
      have := mul_le_mul_of_nonneg_left hr₀1 (le_of_lt (Real.exp_pos 1))
      rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero] at this
    have := Real.log_le_log (Real.exp_pos 1) h1
    rwa [Real.log_exp] at this
  have hw : ∀ i ∈ A, 0 ≤ w i := by
    intro i _
    have ht_nn : 0 ≤ Theorem42.tVal (a i) := le_max_left _ _
    have hpos : 0 < Real.log (1 / r₀) + 2 * Theorem42.tVal (a i) / β := by positivity
    exact inv_nonneg.mpr (le_of_lt hpos)
  have hr : ∀ i ∈ A, 0 < r i := fun i _ => mul_pos hr₀0 (Real.exp_pos _)
  have hd_nonneg : ∀ i ∈ A, 0 ≤ d i := fun i _ => measureReal_nonneg
  let M : ℝ := ∑ i ∈ A, w i * d i
  have hweighted := LogMixture.weighted (TraceEmbedding.emb μ) hμ_tail
    (TraceEmbedding.emb_good hμ_good) hw hf hd ht hm hb (M := M) rfl
  rw [TraceEmbedding.emb_energy μ] at hweighted
  set I_cross := ∑ i ∈ A, w i * LogKernel.energy (TraceEmbedding.emb μ) (f_blk i)
  set I_σ := ∑ i ∈ A, ∑ j ∈ A, w i * w j * LogKernel.energy (f_blk i) (f_blk j)
  set I_diff := 2 * M * I_cross - M ^ 2 * TraceEmbedding.energy μ - I_σ
  have hdiff_nonneg : 0 ≤ I_diff := by dsimp only [I_diff]; linarith
  have hself := MasterCircle.circle_self_energy_bound A w d ℓ r
    (fun i j => LogKernel.energy (f_blk i) (f_blk j)) hw hr hoff hdiag
  exact Paper5Chain.chain_theorem_4_2_raw_R1_R2 A τ a d intHr
    hK hT hT8 hr₀0 hr₀1 hβ hC₀ hC₁ hC₂ hL hdeltaT hE rfl ha_pos hd_nonneg hd_ge1
    ht_le hbudget hR1_single hdiff_nonneg rfl hself hfubini
    hτ_Icc hpot f g P hg_meas hfs_tail hR2_int hP_card hf_reg hT_large

#print axioms concrete_theorem_4_2_raw_R1_R2

/-- Concrete circle-regularized block measure `σ_{Z, r} = ∑_{z ∈ Z} ω_{z, r}` built
directly from `TraceCircleMeasure.ω`. -/
noncomputable def blockCircleMeasure (Z : Finset ℂ) (r : ℝ) : Measure ℂ :=
  ∑ z ∈ Z, TraceCircleMeasure.ω z r

/-- Concrete regularized constraint function
`H_r(x; H) = ℓ + ∑_{z ∈ Z} log max(r, |x - z|) + H |Z|`. -/
noncomputable def regularizedConstraint (Z : Finset ℂ) (ℓ r H : ℝ) (x : ℝ) : ℝ :=
  ℓ + (∑ z ∈ Z, Real.log (max r ‖(x : ℂ) - z‖)) + H * (Z.card : ℝ)

lemma blockCircleMeasure_apply (Z : Finset ℂ) (r : ℝ) (s : Set ℂ) :
    blockCircleMeasure Z r s = ∑ z ∈ Z, TraceCircleMeasure.ω z r s := by
  unfold blockCircleMeasure
  induction Z using Finset.induction_on with
  | empty => simp
  | insert a t ha ih => rw [Finset.sum_insert ha, Measure.coe_add, Pi.add_apply, ih, Finset.sum_insert ha]

lemma blockCircleMeasure_real_univ (Z : Finset ℂ) (r : ℝ) :
    (blockCircleMeasure Z r).real Set.univ = (Z.card : ℝ) := by
  rw [Measure.real, blockCircleMeasure_apply]
  have h1 : ∀ z ∈ Z, TraceCircleMeasure.ω z r Set.univ = 1 := fun z _ => measure_univ
  rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one, ENNReal.toReal_natCast]

lemma blockCircleMeasure_isFinite (Z : Finset ℂ) (r : ℝ) :
    IsFiniteMeasure (blockCircleMeasure Z r) := by
  refine ⟨?_⟩
  rw [blockCircleMeasure_apply]
  have h1 : ∀ z ∈ Z, TraceCircleMeasure.ω z r Set.univ = 1 := fun z _ => measure_univ
  rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one]
  exact ENNReal.natCast_lt_top _

lemma blockCircleMeasure_nullSingleton (Z : Finset ℂ) {r : ℝ} (hr : 0 < r) :
    NullSingletonClass (blockCircleMeasure Z r) := by
  constructor
  intro w
  rw [blockCircleMeasure_apply]
  refine Finset.sum_eq_zero fun z _ => ?_
  have := TraceCircleMeasure.no_atom z hr
  exact measure_singleton w

lemma blockCircleMeasure_tail_int (Z : Finset ℂ) (r : ℝ) :
    Integrable (fun x => Real.log (LogKernel.d x)) (blockCircleMeasure Z r) := by
  unfold blockCircleMeasure
  induction Z using Finset.induction_on with
  | empty => simp [integrable_zero_measure]
  | insert a t ha ih =>
    rw [Finset.sum_insert ha]
    exact (TraceCircleMeasure.tail_int a r).add_measure ih

lemma blockCircleMeasure_first_int (Z : Finset ℂ) (r : ℝ) :
    Integrable (fun x => ‖x‖) (blockCircleMeasure Z r) := by
  unfold blockCircleMeasure
  induction Z using Finset.induction_on with
  | empty => simp [integrable_zero_measure]
  | insert a t ha ih =>
    rw [Finset.sum_insert ha]
    exact (TraceCircleMeasure.first_int a r).add_measure ih

lemma prod_blockCircleMeasure (ν : Measure ℂ) [SFinite ν] (Z : Finset ℂ) (r : ℝ) :
    ν.prod (blockCircleMeasure Z r) = ∑ z ∈ Z, ν.prod (TraceCircleMeasure.ω z r) := by
  unfold blockCircleMeasure
  induction Z using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    have : IsFiniteMeasure (∑ z ∈ t, TraceCircleMeasure.ω z r) := blockCircleMeasure_isFinite t r
    rw [Finset.sum_insert ha, Measure.prod_add, ih, Finset.sum_insert ha]

lemma blockCircleMeasure_mixed_good (ν : Measure ℂ) [IsFiniteMeasure ν]
    (hν : Integrable (fun x => ‖x‖) ν) (Z : Finset ℂ) {r : ℝ} (hr : 0 < r) :
    LogKernel.good ν (blockCircleMeasure Z r) := by
  unfold LogKernel.good
  rw [prod_blockCircleMeasure]
  induction Z using Finset.induction_on with
  | empty => simp [integrable_zero_measure]
  | insert a t ha ih =>
    rw [Finset.sum_insert ha]
    exact (TraceCircleMeasure.mixed_good ν hν a hr).add_measure ih

lemma blockCircleMeasure_pair_good (Z₁ Z₂ : Finset ℂ) {r₁ r₂ : ℝ} (_hr₁ : 0 < r₁) (hr₂ : 0 < r₂) :
    LogKernel.good (blockCircleMeasure Z₁ r₁) (blockCircleMeasure Z₂ r₂) := by
  have := blockCircleMeasure_isFinite Z₁ r₁
  exact blockCircleMeasure_mixed_good _ (blockCircleMeasure_first_int Z₁ r₁) Z₂ hr₂

lemma blockCircleMeasure_mixed_energy (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ_first : Integrable (fun x => ‖x‖) (TraceEmbedding.emb μ))
    (Z : Finset ℂ) {r : ℝ} (hr : 0 < r) :
    LogKernel.energy (TraceEmbedding.emb μ) (blockCircleMeasure Z r) =
      ∑ z ∈ Z, ∫ x : ℝ, Real.log (max r ‖(x : ℂ) - z‖) ∂μ := by
  unfold LogKernel.energy
  rw [prod_blockCircleMeasure]
  induction Z using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    have hgood_a : Integrable (fun p : ℂ × ℂ => Real.log ‖p.1 - p.2‖)
        ((TraceEmbedding.emb μ).prod (TraceCircleMeasure.ω a r)) :=
      TraceCircleMeasure.mixed_good (TraceEmbedding.emb μ) hμ_first a hr
    have hgood_t : Integrable (fun p : ℂ × ℂ => Real.log ‖p.1 - p.2‖)
        (∑ z ∈ t, (TraceEmbedding.emb μ).prod (TraceCircleMeasure.ω z r)) := by
      rw [← prod_blockCircleMeasure]
      exact blockCircleMeasure_mixed_good (TraceEmbedding.emb μ) hμ_first t hr
    rw [Finset.sum_insert ha, integral_add_measure hgood_a hgood_t, ih, Finset.sum_insert ha]
    congr 1
    change LogKernel.energy (TraceEmbedding.emb μ) (TraceCircleMeasure.ω a r) = _
    rw [TraceCircleMeasure.mixed_energy (TraceEmbedding.emb μ) hμ_first a hr,
        TraceEmbedding.emb, integral_map Complex.measurable_ofReal.aemeasurable
        (show Measurable (fun u : ℂ => Real.log (max r ‖u - a‖)) by fun_prop).aestronglyMeasurable]

lemma circle_log_integrable (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ_first : Integrable (fun x => ‖x‖) (TraceEmbedding.emb μ))
    (z : ℂ) {r : ℝ} (hr : 0 < r) :
    Integrable (fun x : ℝ => Real.log (max r ‖(x : ℂ) - z‖)) μ := by
  have hg := TraceCircleMeasure.mixed_good (TraceEmbedding.emb μ) hμ_first z hr
  unfold LogKernel.good at hg
  have hj := hg.integral_prod_left
  have hf : Integrable (fun u : ℂ => Real.log (max r ‖u - z‖)) (TraceEmbedding.emb μ) :=
    hj.congr (Filter.Eventually.of_forall fun u => TraceCircleMeasure.potential u z hr)
  have hh : Measurable (fun u : ℂ => Real.log (max r ‖u - z‖)) := by fun_prop
  rwa [TraceEmbedding.emb, integrable_map_measure hh.aestronglyMeasurable
    Complex.measurable_ofReal.aemeasurable] at hf

/-- Exact Fubini identity for a single circle-regularized block (completely eliminates `hfubini`!):
`LogKernel.energy (emb μ) (σ_{Z, r}) + ℓ = (∫ x, H_r(x; H) ∂μ) - H * |Z|`. -/
theorem blockCircleMeasure_fubini_single (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ_first : Integrable (fun x => ‖x‖) (TraceEmbedding.emb μ))
    (Z : Finset ℂ) (ℓ : ℝ) {r : ℝ} (hr : 0 < r) (H : ℝ) :
    LogKernel.energy (TraceEmbedding.emb μ) (blockCircleMeasure Z r) + ℓ =
      (∫ x : ℝ, regularizedConstraint Z ℓ r H x ∂μ) - H * (Z.card : ℝ) := by
  rw [blockCircleMeasure_mixed_energy μ hμ_first Z hr]
  have hint_sum : Integrable (fun x : ℝ => ∑ z ∈ Z, Real.log (max r ‖(x : ℂ) - z‖)) μ :=
    integrable_finsetSum Z fun z _ => circle_log_integrable μ hμ_first z hr
  have hint_const1 : Integrable (fun _ : ℝ => ℓ) μ := integrable_const _
  have hint_const2 : Integrable (fun _ : ℝ => H * (Z.card : ℝ)) μ := integrable_const _
  have hint12 : Integrable (fun x : ℝ => ℓ + ∑ z ∈ Z, Real.log (max r ‖(x : ℂ) - z‖)) μ :=
    hint_const1.add hint_sum
  unfold regularizedConstraint
  rw [integral_add hint12 hint_const2,
      integral_add hint_const1 hint_sum,
      integral_const, integral_const, probReal_univ, one_smul, one_smul,
      integral_finsetSum Z fun z _ => circle_log_integrable μ hμ_first z hr]
  ring

/-- Weighted Fubini identity across any finite set `S` of circle-regularized blocks
(directly eliminates `hfubini` in Proposition 3.1 and Theorem 4.2!). -/
theorem blockCircleMeasure_fubini_identity {ι : Type*} (S : Finset ι)
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ_first : Integrable (fun x => ‖x‖) (TraceEmbedding.emb μ))
    (w ℓ r : ι → ℝ) (Z : ι → Finset ℂ) (H : ℝ)
    (hr : ∀ i ∈ S, 0 < r i) :
    (∑ i ∈ S, w i * LogKernel.energy (TraceEmbedding.emb μ) (blockCircleMeasure (Z i) (r i))) +
      (∑ j ∈ S, w j * ℓ j) =
    (∑ i ∈ S, w i * ∫ x : ℝ, regularizedConstraint (Z i) (ℓ i) (r i) H x ∂μ) -
      H * (∑ i ∈ S, w i * (blockCircleMeasure (Z i) (r i)).real Set.univ) := by
  have h1 : ∀ i ∈ S,
      w i * LogKernel.energy (TraceEmbedding.emb μ) (blockCircleMeasure (Z i) (r i)) + w i * ℓ i =
      w i * (∫ x : ℝ, regularizedConstraint (Z i) (ℓ i) (r i) H x ∂μ) -
        H * (w i * (blockCircleMeasure (Z i) (r i)).real Set.univ) := by
    intro i hi
    rw [blockCircleMeasure_real_univ]
    have hsingle := blockCircleMeasure_fubini_single μ hμ_first (Z i) (ℓ i) (hr i hi) H
    linear_combination w i * hsingle
  calc (∑ i ∈ S, w i * LogKernel.energy (TraceEmbedding.emb μ) (blockCircleMeasure (Z i) (r i))) +
        (∑ j ∈ S, w j * ℓ j)
      = ∑ i ∈ S, (w i * LogKernel.energy (TraceEmbedding.emb μ) (blockCircleMeasure (Z i) (r i)) +
          w i * ℓ i) := (Finset.sum_add_distrib).symm
    _ = ∑ i ∈ S, (w i * (∫ x : ℝ, regularizedConstraint (Z i) (ℓ i) (r i) H x ∂μ) -
          H * (w i * (blockCircleMeasure (Z i) (r i)).real Set.univ)) := Finset.sum_congr rfl h1
    _ = (∑ i ∈ S, w i * ∫ x : ℝ, regularizedConstraint (Z i) (ℓ i) (r i) H x ∂μ) -
          ∑ i ∈ S, H * (w i * (blockCircleMeasure (Z i) (r i)).real Set.univ) :=
          Finset.sum_sub_distrib _ _
    _ = (∑ i ∈ S, w i * ∫ x : ℝ, regularizedConstraint (Z i) (ℓ i) (r i) H x ∂μ) -
          H * (∑ i ∈ S, w i * (blockCircleMeasure (Z i) (r i)).real Set.univ) := by
          rw [← Finset.mul_sum]

lemma blockCircleMeasure_prod (Z₁ : Finset ℂ) (r₁ : ℝ) (ν : Measure ℂ) [SFinite ν] :
    (blockCircleMeasure Z₁ r₁).prod ν = ∑ z ∈ Z₁, (TraceCircleMeasure.ω z r₁).prod ν := by
  unfold blockCircleMeasure
  induction Z₁ using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    have : IsFiniteMeasure (∑ z ∈ t, TraceCircleMeasure.ω z r₁) := blockCircleMeasure_isFinite t r₁
    rw [Finset.sum_insert ha, Measure.add_prod, ih, Finset.sum_insert ha]

lemma omega_blockCircleMeasure_energy (z : ℂ) (Z₂ : Finset ℂ) {r₁ r₂ : ℝ}
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) :
    LogKernel.energy (TraceCircleMeasure.ω z r₁) (blockCircleMeasure Z₂ r₂) =
      ∑ w ∈ Z₂, TracePoisson.pair z w r₁ r₂ := by
  unfold LogKernel.energy
  rw [prod_blockCircleMeasure]
  induction Z₂ using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    have hgood_a : Integrable (fun p : ℂ × ℂ => Real.log ‖p.1 - p.2‖)
        ((TraceCircleMeasure.ω z r₁).prod (TraceCircleMeasure.ω a r₂)) :=
      TraceCircleMeasure.circle_good z a hr₁ hr₂
    have hgood_t : Integrable (fun p : ℂ × ℂ => Real.log ‖p.1 - p.2‖)
        (∑ w ∈ t, (TraceCircleMeasure.ω z r₁).prod (TraceCircleMeasure.ω w r₂)) := by
      rw [← prod_blockCircleMeasure]
      exact blockCircleMeasure_mixed_good _ (TraceCircleMeasure.first_int z r₁) t hr₂
    rw [Finset.sum_insert ha, integral_add_measure hgood_a hgood_t, ih, Finset.sum_insert ha]
    congr 1
    exact TraceCircleMeasure.circle_energy z a hr₁ hr₂

/-- Exact circle-pair energy formula for block circle measures `σ_{Z₁, r₁}` and `σ_{Z₂, r₂}`. -/
theorem blockCircleMeasure_pair_energy (Z₁ Z₂ : Finset ℂ) {r₁ r₂ : ℝ}
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) :
    LogKernel.energy (blockCircleMeasure Z₁ r₁) (blockCircleMeasure Z₂ r₂) =
      TracePoisson.pairBlock Z₁ Z₂ r₁ r₂ := by
  have := blockCircleMeasure_isFinite Z₂ r₂
  unfold LogKernel.energy TracePoisson.pairBlock
  rw [blockCircleMeasure_prod]
  induction Z₁ using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    have hgood_a : Integrable (fun p : ℂ × ℂ => Real.log ‖p.1 - p.2‖)
        ((TraceCircleMeasure.ω a r₁).prod (blockCircleMeasure Z₂ r₂)) :=
      blockCircleMeasure_mixed_good _ (TraceCircleMeasure.first_int a r₁) Z₂ hr₂
    have hgood_t : Integrable (fun p : ℂ × ℂ => Real.log ‖p.1 - p.2‖)
        (∑ z ∈ t, (TraceCircleMeasure.ω z r₁).prod (blockCircleMeasure Z₂ r₂)) := by
      rw [← blockCircleMeasure_prod]
      exact blockCircleMeasure_pair_good t Z₂ hr₁ hr₂
    rw [Finset.sum_insert ha, integral_add_measure hgood_a hgood_t, ih, Finset.sum_insert ha]
    congr 1
    exact omega_blockCircleMeasure_energy a Z₂ hr₁ hr₂

/-- Off-diagonal block energy lower bound derived from disjointness and discrete axiom (1.3). -/
theorem blockCircleMeasure_hoff_of_sep1 (Z₁ Z₂ : Finset ℂ) {ℓ₁ ℓ₂ r₁ r₂ : ℝ}
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (hdisj : Disjoint Z₁ Z₂)
    (hsep1 : 0 ≤ (Z₂.card : ℝ) * ℓ₁ + (Z₁.card : ℝ) * ℓ₂ +
      ∑ z ∈ Z₁, ∑ w ∈ Z₂, Real.log ‖z - w‖) :
    -((Z₂.card : ℝ) * ℓ₁ + (Z₁.card : ℝ) * ℓ₂) ≤
      LogKernel.energy (blockCircleMeasure Z₁ r₁) (blockCircleMeasure Z₂ r₂) := by
  rw [blockCircleMeasure_pair_energy Z₁ Z₂ hr₁ hr₂]
  unfold TracePoisson.pairBlock
  have hsum : ∑ z ∈ Z₁, ∑ w ∈ Z₂, Real.log ‖z - w‖ ≤
      ∑ z ∈ Z₁, ∑ w ∈ Z₂, TracePoisson.pair z w r₁ r₂ := by
    refine Finset.sum_le_sum fun z hz => Finset.sum_le_sum fun w hw => ?_
    have hne : z ≠ w := fun hzw => (Finset.disjoint_left.mp hdisj hz) (hzw ▸ hw)
    have hpos : 0 < ‖z - w‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    exact (Real.log_le_log hpos (le_max_right r₁ ‖z - w‖)).trans
      (TracePoisson.pair_lower z w r₁ r₂ hr₁ hr₂)
  linarith

/-- Diagonal block energy lower bound derived from discrete self-separation axiom (1.4)
using `Z.erase z` (avoiding reliance on `Real.log 0 = 0`). -/
theorem blockCircleMeasure_hdiag_of_sep2 (Z : Finset ℂ) {ℓ r : ℝ}
    (hr : 0 < r)
    (hsep2 : 0 ≤ 2 * (Z.card : ℝ) * ℓ + ∑ z ∈ Z, ∑ w ∈ Z.erase z, Real.log ‖z - w‖) :
    -2 * (Z.card : ℝ) * ℓ + (Z.card : ℝ) * Real.log r ≤
      LogKernel.energy (blockCircleMeasure Z r) (blockCircleMeasure Z r) := by
  rw [blockCircleMeasure_pair_energy Z Z hr hr]
  unfold TracePoisson.pairBlock
  have hrow : ∀ z ∈ Z, Real.log r + ∑ w ∈ Z.erase z, Real.log ‖z - w‖ ≤
      ∑ w ∈ Z, TracePoisson.pair z w r r := by
    intro z hz
    rw [← Finset.add_sum_erase _ _ hz, TracePoisson.pair_self z r hr]
    refine add_le_add le_rfl (Finset.sum_le_sum fun w hw => ?_)
    have hne : z ≠ w := (Finset.ne_of_mem_erase hw).symm
    have hpos : 0 < ‖z - w‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    exact (Real.log_le_log hpos (le_max_right r ‖z - w‖)).trans
      (TracePoisson.pair_lower z w r r hr hr)
  have hsum := Finset.sum_le_sum hrow
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at hsum
  linarith

lemma regularizedConstraint_integrable (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ_first : Integrable (fun x => ‖x‖) (TraceEmbedding.emb μ))
    (Z : Finset ℂ) (ℓ : ℝ) {r : ℝ} (hr : 0 < r) (H : ℝ) :
    Integrable (regularizedConstraint Z ℓ r H) μ := by
  unfold regularizedConstraint
  have hsum : Integrable (fun x : ℝ => ∑ z ∈ Z, Real.log (max r ‖(x : ℂ) - z‖)) μ :=
    integrable_finsetSum Z fun z _ => circle_log_integrable μ hμ_first z hr
  exact ((integrable_const ℓ).add hsum).add (integrable_const (H * (Z.card : ℝ)))

/-- Pointwise lower bound for weighted sums of `regularizedConstraint`:
if `ℓ_i ≥ 0`, `a_i ≥ 0`, `H ≥ 0`, `r > 0`, then
`-M log(1/r) ≤ ∑_{i ∈ S} a_i H_i^r(x; H)`. -/
theorem regularizedConstraint_lower {ι : Type*} (S : Finset ι)
    (a ℓ : ι → ℝ) (Z : ι → Finset ℂ) {r H : ℝ}
    (hr : 0 < r) (hH : 0 ≤ H)
    (ha : ∀ i ∈ S, 0 ≤ a i) (hℓ : ∀ i ∈ S, 0 ≤ ℓ i) (x : ℝ) :
    -((∑ i ∈ S, a i * ((Z i).card : ℝ)) * Real.log (1 / r)) ≤
      ∑ i ∈ S, a i * regularizedConstraint (Z i) (ℓ i) r H x := by
  rw [Finset.sum_mul, ← Finset.sum_neg_distrib]
  refine Finset.sum_le_sum fun i hi => ?_
  have hsingle : -(((Z i).card : ℝ) * Real.log (1 / r)) ≤
      regularizedConstraint (Z i) (ℓ i) r H x := by
    unfold regularizedConstraint
    have hlog_inv : Real.log (1 / r) = -Real.log r := by rw [one_div, Real.log_inv]
    have hsum_log : ((Z i).card : ℝ) * Real.log r ≤
        ∑ z ∈ Z i, Real.log (max r ‖(x : ℂ) - z‖) := by
      calc ((Z i).card : ℝ) * Real.log r
          = ∑ _z ∈ Z i, Real.log r := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ z ∈ Z i, Real.log (max r ‖(x : ℂ) - z‖) :=
            Finset.sum_le_sum fun z _ => Real.log_le_log hr (le_max_left _ _)
    have h1 : 0 ≤ ℓ i := hℓ i hi
    have h2 : 0 ≤ H * ((Z i).card : ℝ) := mul_nonneg hH (Nat.cast_nonneg _)
    rw [hlog_inv]
    linarith
  have hmul := mul_le_mul_of_nonneg_left hsingle (ha i hi)
  linarith

/-- Fully concrete Proposition 3.1 on `blockCircleMeasure (Z i) (r i)` directly from
discrete separation axioms (1.3)–(1.4):
ZERO `hoff`, ZERO `hdiag`, ZERO `hfubini`, ZERO `hdiff_nonneg`, ZERO `hdiff_expand`,
ZERO `hself`, ZERO block-measure regularity hypotheses! -/
theorem concrete_circle_master_inequality {ι : Type*} [DecidableEq ι] (S : Finset ι)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass (TraceEmbedding.emb μ)]
    (hμ_first : Integrable (fun x => ‖x‖) (TraceEmbedding.emb μ))
    (hμ_tail : Integrable (fun x => Real.log (LogKernel.d x)) (TraceEmbedding.emb μ))
    (hμ_good : TraceGood.finiteLog μ)
    (w ℓ r : ι → ℝ) (Z : ι → Finset ℂ) {H : ℝ}
    (hw : ∀ i ∈ S, 0 ≤ w i)
    (hr : ∀ i ∈ S, 0 < r i)
    (hdisj : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Disjoint (Z i) (Z j))
    (hsep1 : ∀ i ∈ S, ∀ j ∈ S, i ≠ j →
      0 ≤ ((Z j).card : ℝ) * ℓ i + ((Z i).card : ℝ) * ℓ j +
        ∑ z ∈ Z i, ∑ w ∈ Z j, Real.log ‖z - w‖)
    (hsep2 : ∀ i ∈ S,
      0 ≤ 2 * ((Z i).card : ℝ) * ℓ i +
        ∑ z ∈ Z i, ∑ w ∈ (Z i).erase z, Real.log ‖z - w‖) :
    let M : ℝ := ∑ i ∈ S, w i * ((Z i).card : ℝ)
    M ^ 2 * (TraceEmbedding.energy μ + 2 * H) ≤
      2 * M * (∑ i ∈ S, w i * ∫ x : ℝ, regularizedConstraint (Z i) (ℓ i) (r i) H x ∂μ) +
        ∑ i ∈ S, w i ^ 2 * ((Z i).card : ℝ) * Real.log (1 / r i) := by
  have hoff : ∀ i ∈ S, ∀ j ∈ S, i ≠ j →
      -(((Z j).card : ℝ) * ℓ i + ((Z i).card : ℝ) * ℓ j) ≤
        LogKernel.energy (blockCircleMeasure (Z i) (r i)) (blockCircleMeasure (Z j) (r j)) :=
    fun i hi j hj hij => blockCircleMeasure_hoff_of_sep1 (Z i) (Z j) (hr i hi) (hr j hj)
      (hdisj i hi j hj hij) (hsep1 i hi j hj hij)
  have hdiag : ∀ i ∈ S,
      -2 * ((Z i).card : ℝ) * ℓ i + ((Z i).card : ℝ) * Real.log (r i) ≤
        LogKernel.energy (blockCircleMeasure (Z i) (r i)) (blockCircleMeasure (Z i) (r i)) :=
    fun i hi => blockCircleMeasure_hdiag_of_sep2 (Z i) (hr i hi) (hsep2 i hi)
  have hmain := concrete_master_circle_inequality S μ hμ_tail hμ_good w ℓ r
    (fun i => ∫ x : ℝ, regularizedConstraint (Z i) (ℓ i) (r i) H x ∂μ)
    (fun i => blockCircleMeasure (Z i) (r i)) (H := H)
    hw hr
    (fun i _ => blockCircleMeasure_isFinite (Z i) (r i))
    (fun i hi => blockCircleMeasure_nullSingleton (Z i) (hr i hi))
    (fun i _ => blockCircleMeasure_tail_int (Z i) (r i))
    (fun i hi => blockCircleMeasure_mixed_good (TraceEmbedding.emb μ) hμ_first (Z i) (hr i hi))
    (fun i hi j hj => blockCircleMeasure_pair_good (Z i) (Z j) (hr i hi) (hr j hj))
    (fun i hi j hj hij => by
      simpa only [blockCircleMeasure_real_univ] using hoff i hi j hj hij)
    (fun i hi => by
      simpa only [blockCircleMeasure_real_univ] using hdiag i hi)
    (blockCircleMeasure_fubini_identity S μ hμ_first w ℓ r Z H hr)
  simpa only [blockCircleMeasure_real_univ] using hmain

private lemma nat_add_one_le_two_pow : ∀ n : ℕ, (n : ℝ) + 1 ≤ (2 : ℝ) ^ n
  | 0 => by norm_num
  | n + 1 => by
    have ih := nat_add_one_le_two_pow n
    have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
    push_cast
    rw [pow_succ]
    linarith

/-- Non-vacuousness / explicit existence of the large-`T` threshold `T₀ ≥ 2`:
for any valid parameters `r₀, β, C₀, C₁, C₂, L`, there exists `T₀ ≥ 2` such that for all
`T ≥ T₀`, `K > 0` with `2^k T ≤ T²` (`k < K`), and `0 ≤ deltaT ≤ exp(-4 T²)`, all three
threshold hypotheses (`hT8`, `hT_large`, `hT_step1`) hold simultaneously. -/
theorem exists_T0_thresholds {r₀ β C₀ C₁ C₂ L : ℝ}
    (hr₀0 : 0 < r₀) (hr₀1 : r₀ ≤ Real.exp (-1)) (hβ : 0 < β)
    (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁) (hC₂ : 0 < C₂) (hL : 0 < L) :
    ∃ T₀ : ℝ, 2 ≤ T₀ ∧
      ∀ (T deltaT : ℝ) (K : ℕ),
        T₀ ≤ T → 0 < K →
        (∀ k : Fin K, (2 : ℝ) ^ (k : ℕ) * T ≤ T ^ 2) →
        0 ≤ deltaT → deltaT ≤ Real.exp (-4 * T ^ 2) →
        (∀ k : Fin K,
          ((2 : ℝ) ^ (k : ℕ) * T) / 8 ≤ ((2 : ℝ) ^ (k : ℕ) * T) / 4 - Real.log 2) ∧
        (2 ≤ min (1 / (16 * C₂)) (1 / (32 * L * (C₂ + 1))) * T) ∧
        (∀ k : Fin K,
          let s := (2 : ℝ) ^ (k : ℕ) * T
          let E₀ := (8 * (max (Real.log (1 / r₀)) (2 / β) * (2 * (1 + C₁) * C₀ + 1))) /
            (min (1 / (16 * C₂)) (1 / (32 * L * (C₂ + 1))) * (K : ℝ))
          2 * deltaT +
            4 * ((2 + 2 * C₁ + Real.log (1 / r₀) + s / β) / E₀) * Real.exp (-s) *
              (Real.log (1 / r₀) + s / β) +
            4 * (1 + C₁) * Real.exp (-s) ≤ (1 / 4) * Real.exp (-s / 2)) := by
  set c₁ := min (1 / (16 * C₂)) (1 / (32 * L * (C₂ + 1)))
  have hc₁ : 0 < c₁ := lt_min (by positivity) (by positivity)
  have hlog_ge1 : 1 ≤ Real.log (1 / r₀) := by
    have h1 : Real.exp 1 ≤ 1 / r₀ := by
      rw [le_div_iff₀ hr₀0]
      have := mul_le_mul_of_nonneg_left hr₀1 (le_of_lt (Real.exp_pos 1))
      rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero] at this
    have := Real.log_le_log (Real.exp_pos 1) h1
    rwa [Real.log_exp] at this
  set K₃ := max (Real.log (1 / r₀)) (2 / β) * (2 * (1 + C₁) * C₀ + 1)
  have hmax_pos : 0 < max (Real.log (1 / r₀)) (2 / β) :=
    lt_of_lt_of_le zero_lt_one (le_trans hlog_ge1 (le_max_left _ _))
  have hK₃_pos : 0 < K₃ := by
    have : 0 < 2 * (1 + C₁) * C₀ + 1 := by positivity
    exact mul_pos hmax_pos this
  set A₁ := 2 + 2 * C₁ + Real.log (1 / r₀) + 1 / β
  have hA₁_pos : 0 < A₁ := by positivity
  set A₂ := 2 + 4 * (1 + C₁) + 4 * (c₁ / (8 * K₃)) * A₁ ^ 2
  have hA₂_pos : 0 < A₂ := by positivity
  set T₀ := max (max 2 (8 * Real.log 2)) (max (2 / c₁) (16384 * A₂))
  refine ⟨T₀, le_trans (le_max_left _ _) (le_max_left _ _), ?_⟩
  intro T deltaT K hT_ge hK hs_le_T2 hdeltaT_nn hdeltaT
  have hT2 : 2 ≤ T := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hT_ge
  have hT_log : 8 * Real.log 2 ≤ T := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hT_ge
  have hT_c₁ : 2 / c₁ ≤ T := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hT_ge
  have hT_A₂ : 16384 * A₂ ≤ T := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hT_ge
  refine ⟨?_, ?_, ?_⟩
  · intro k
    have hTs : T ≤ (2 : ℝ) ^ (k : ℕ) * T :=
      le_mul_of_one_le_left (by linarith) (one_le_pow₀ (by norm_num))
    linarith
  · calc 2 = c₁ * (2 / c₁) := by field_simp [ne_of_gt hc₁]
      _ ≤ c₁ * T := mul_le_mul_of_nonneg_left hT_c₁ (le_of_lt hc₁)
  · intro k
    dsimp only
    set s := (2 : ℝ) ^ (k : ℕ) * T
    have hTs : T ≤ s := le_mul_of_one_le_left (by linarith) (one_le_pow₀ (by norm_num))
    have hs2 : 2 ≤ s := le_trans hT2 hTs
    have hs1 : 1 ≤ s := by linarith
    have hs_pos : 0 < s := by linarith
    have hk_last : K - 1 < K := by omega
    have hKT : (K : ℝ) ≤ T := by
      have hK_pow : (K : ℝ) ≤ (2 : ℝ) ^ (K - 1) := by
        have h1 := nat_add_one_le_two_pow (K - 1)
        have hK_eq : ((K - 1 : ℕ) : ℝ) + 1 = (K : ℝ) := by exact_mod_cast (by omega : K - 1 + 1 = K)
        linarith
      have hT_bd : (2 : ℝ) ^ (K - 1) * T ≤ T * T := by
        simpa [sq] using hs_le_T2 ⟨K - 1, hk_last⟩
      have hpow_le : (2 : ℝ) ^ (K - 1) ≤ T := le_of_mul_le_mul_right hT_bd (by linarith)
      exact le_trans hK_pow hpow_le
    have hKs : (K : ℝ) ≤ s := le_trans hKT hTs
    set E₀ := (8 * K₃) / (c₁ * (K : ℝ))
    have hinv_E₀ : 1 / E₀ ≤ (c₁ / (8 * K₃)) * s := by
      have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
      have hinv_eq : 1 / E₀ = (c₁ / (8 * K₃)) * (K : ℝ) := by
        dsimp only [E₀]; field_simp [ne_of_gt hc₁, ne_of_gt hK₃_pos, ne_of_gt hK_pos]
      rw [hinv_eq]
      exact mul_le_mul_of_nonneg_left hKs (by positivity)
    have hs_4T2 : s ≤ 4 * T ^ 2 := by
      have := hs_le_T2 k
      nlinarith [sq_nonneg T]
    have hdelta_es : deltaT ≤ Real.exp (-s) :=
      le_trans hdeltaT (Real.exp_le_exp.mpr (by linarith))
    have h2delta : 2 * deltaT ≤ 2 * s ^ 3 * Real.exp (-s) := by
      have h1s3 : 1 ≤ s ^ 3 := one_le_pow₀ hs1
      have hexp_pos : 0 < Real.exp (-s) := Real.exp_pos (-s)
      calc 2 * deltaT ≤ 2 * Real.exp (-s) := by linarith
        _ = 2 * 1 * Real.exp (-s) := by ring
        _ ≤ 2 * s ^ 3 * Real.exp (-s) := by
            gcongr
    have h4C1 : 4 * (1 + C₁) * Real.exp (-s) ≤ 4 * (1 + C₁) * s ^ 3 * Real.exp (-s) := by
      have h1s3 : 1 ≤ s ^ 3 := one_le_pow₀ hs1
      have hC1' : 0 ≤ 4 * (1 + C₁) := by positivity
      have hexp_pos : 0 ≤ Real.exp (-s) := le_of_lt (Real.exp_pos (-s))
      calc 4 * (1 + C₁) * Real.exp (-s) = (4 * (1 + C₁) * 1) * Real.exp (-s) := by ring
        _ ≤ (4 * (1 + C₁) * s ^ 3) * Real.exp (-s) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1s3 hC1') hexp_pos
        _ = 4 * (1 + C₁) * s ^ 3 * Real.exp (-s) := by ring
    have hA1_1 : 2 + 2 * C₁ + Real.log (1 / r₀) + s / β ≤ A₁ * s := by
      dsimp only [A₁]
      have h1 : 2 + 2 * C₁ + Real.log (1 / r₀) ≤ (2 + 2 * C₁ + Real.log (1 / r₀)) * s :=
        le_mul_of_one_le_right (by positivity) hs1
      have h2 : s / β = (1 / β) * s := by ring
      linarith
    have hA1_2 : Real.log (1 / r₀) + s / β ≤ A₁ * s := by
      have h1 : 0 ≤ 2 + 2 * C₁ := by positivity
      linarith
    have hmid_term :
        4 * ((2 + 2 * C₁ + Real.log (1 / r₀) + s / β) / E₀) * Real.exp (-s) *
            (Real.log (1 / r₀) + s / β) ≤
          4 * (c₁ / (8 * K₃)) * A₁ ^ 2 * s ^ 3 * Real.exp (-s) := by
      have hE₀_pos : 0 < E₀ := by dsimp only [E₀]; positivity
      have hdiv_le : (2 + 2 * C₁ + Real.log (1 / r₀) + s / β) / E₀ ≤
          (c₁ / (8 * K₃)) * A₁ * s ^ 2 := by
        rw [div_eq_mul_inv, ← one_div]
        calc (2 + 2 * C₁ + Real.log (1 / r₀) + s / β) * (1 / E₀)
            ≤ (A₁ * s) * ((c₁ / (8 * K₃)) * s) :=
              mul_le_mul hA1_1 hinv_E₀ (by positivity) (by positivity)
          _ = (c₁ / (8 * K₃)) * A₁ * s ^ 2 := by ring
      have hprod : 4 * ((2 + 2 * C₁ + Real.log (1 / r₀) + s / β) / E₀) *
            (Real.log (1 / r₀) + s / β) ≤
          4 * ((c₁ / (8 * K₃)) * A₁ * s ^ 2) * (A₁ * s) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hdiv_le (by norm_num)) hA1_2 (by positivity) (by positivity)
      have hprod' : 4 * ((2 + 2 * C₁ + Real.log (1 / r₀) + s / β) / E₀) *
            (Real.log (1 / r₀) + s / β) ≤
          4 * (c₁ / (8 * K₃)) * A₁ ^ 2 * s ^ 3 := by
        calc 4 * ((2 + 2 * C₁ + Real.log (1 / r₀) + s / β) / E₀) *
              (Real.log (1 / r₀) + s / β)
            ≤ 4 * ((c₁ / (8 * K₃)) * A₁ * s ^ 2) * (A₁ * s) := hprod
          _ = 4 * (c₁ / (8 * K₃)) * A₁ ^ 2 * s ^ 3 := by ring
      have hexp := mul_le_mul_of_nonneg_right hprod' (le_of_lt (Real.exp_pos (-s)))
      linarith [hexp]
    have hcomb_A₂ :
        2 * deltaT +
          4 * ((2 + 2 * C₁ + Real.log (1 / r₀) + s / β) / E₀) * Real.exp (-s) *
            (Real.log (1 / r₀) + s / β) +
          4 * (1 + C₁) * Real.exp (-s) ≤ A₂ * s ^ 3 * Real.exp (-s) := by
      dsimp only [A₂]
      linarith
    have hpoly_exp : s ^ 4 / 4096 ≤ Real.exp (s / 2) := by
      have h1 : s / 8 ≤ Real.exp (s / 8) := by linarith [Real.add_one_le_exp (s / 8)]
      have hpow4 : (s / 8) ^ 4 ≤ (Real.exp (s / 8)) ^ 4 :=
        pow_le_pow_left₀ (by positivity) h1 4
      have hexp4 : (Real.exp (s / 8)) ^ 4 = Real.exp (s / 2) := by
        rw [← Real.exp_nat_mul]; congr 1; ring
      have hs4_eq : (s / 8) ^ 4 = s ^ 4 / 4096 := by ring
      linarith
    have hs_A₂ : 16384 * A₂ ≤ s := le_trans hT_A₂ hTs
    have h4A₂_s4 : 4 * A₂ * s ^ 3 ≤ s ^ 4 / 4096 := by
      have hs3 : 0 ≤ s ^ 3 := by positivity
      have hmul := mul_le_mul_of_nonneg_right hs_A₂ hs3
      calc 4 * A₂ * s ^ 3 = (16384 * A₂) * s ^ 3 / 4096 := by ring
        _ ≤ s * s ^ 3 / 4096 := div_le_div_of_nonneg_right hmul (by norm_num)
        _ = s ^ 4 / 4096 := by ring
    have h4A₂_exp : 4 * A₂ * s ^ 3 ≤ Real.exp (s / 2) := le_trans h4A₂_s4 hpoly_exp
    have htail : A₂ * s ^ 3 * Real.exp (-s) ≤ (1 / 4) * Real.exp (-s / 2) := by
      have hmul := mul_le_mul_of_nonneg_right h4A₂_exp (le_of_lt (Real.exp_pos (-s)))
      have hexp_split : Real.exp (s / 2) * Real.exp (-s) = Real.exp (-s / 2) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [hexp_split] at hmul
      linarith
    exact le_trans hcomb_A₂ htail

/-- Fully concrete end-to-end Theorem 4.2 on `μ : Measure ℝ` and `blockCircleMeasure (Z i) (r_i)`:
derives `hoff`, `hdiag`, `hfubini`, `M_s` decay (`Theorem42.step1_deleted_mass`), Step 1 `L¹(τ)`
Bochner truncation bound (`Theorem42IntervalSplit.step1_fs_L1_bound`), `hfs_tail`, `hP_card`,
`hstep3a`, `hstep2`, `hLower`, `hUpper`, `hdiff_nonneg`, `hdiff_expand`, `hself`, and all
block-measure regularity hypotheses directly from discrete separation axioms (1.3)–(1.4),
unified `(R1)` on sublists of `F_star`, signed Bochner step-1 admissibility, `(R2)`, and
`GoodSubmeasure` `τ`. -/
theorem concrete_circle_theorem_4_2_full {ι : Type*} [DecidableEq ι] (F_star : Finset ι)
    (μ τ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass (TraceEmbedding.emb μ)]
    (hμ_first : Integrable (fun x => ‖x‖) (TraceEmbedding.emb μ))
    (hμ_tail : Integrable (fun x => Real.log (LogKernel.d x)) (TraceEmbedding.emb μ))
    (hμ_good : TraceGood.finiteLog μ)
    {a_lo b_hi : ℝ}
    (a ℓ : ι → ℝ) (Z : ι → Finset ℂ)
    {r₀ β T C₀ C₁ C₂ L deltaT H : ℝ} {K : ℕ}
    (hK : 0 < K) (hT : 2 ≤ T)
    (hs_le_T2 : ∀ k : Fin K, (2 : ℝ) ^ (k : ℕ) * T ≤ T ^ 2)
    (hT8 : ∀ k : Fin K, ((2 : ℝ) ^ (k : ℕ) * T) / 8 ≤ ((2 : ℝ) ^ (k : ℕ) * T) / 4 - Real.log 2)
    (hr₀0 : 0 < r₀) (hr₀1 : r₀ ≤ Real.exp (-1)) (hβ : 0 < β) (hH : 0 ≤ H)
    (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁) (hC₂ : 0 < C₂) (hL : 0 < L)
    (hdeltaT_nn : 0 ≤ deltaT) (hdeltaT : deltaT ≤ Real.exp (-4 * T ^ 2))
    (hE : 0 < TraceEmbedding.energy μ + 2 * H)
    (ha_pos : ∀ i ∈ F_star, 0 < a i)
    (hℓ_nn : ∀ i ∈ F_star, 0 ≤ ℓ i)
    (hZ_ne : ∀ i ∈ F_star, 1 ≤ ((Z i).card : ℝ))
    (hbudget : ∑ i ∈ F_star, a i * ((Z i).card : ℝ) ≤ C₀)
    -- Discrete separation axioms (1.3)–(1.4):
    (hdisj : ∀ i ∈ F_star, ∀ j ∈ F_star, i ≠ j → Disjoint (Z i) (Z j))
    (hsep1 : ∀ i ∈ F_star, ∀ j ∈ F_star, i ≠ j →
      0 ≤ ((Z j).card : ℝ) * ℓ i + ((Z i).card : ℝ) * ℓ j +
        ∑ z ∈ Z i, ∑ w ∈ Z j, Real.log ‖z - w‖)
    (hsep2 : ∀ i ∈ F_star,
      0 ≤ 2 * ((Z i).card : ℝ) * ℓ i +
        ∑ z ∈ Z i, ∑ w ∈ (Z i).erase z, Real.log ‖z - w‖)
    -- Unified (R1) on arbitrary subsets `S ⊆ F_star`:
    (hR1 : ∀ S ⊆ F_star, ∀ r : ℝ, 0 < r → r ≤ r₀ →
      ∑ i ∈ S, a i * (∫ x : ℝ, regularizedConstraint (Z i) (ℓ i) r H x ∂μ) ≤
        deltaT + C₁ * r ^ β)
    -- Raw `GoodSubmeasure` (`τ ≤ 2 μ`, `τ[a,b] = 1`, `L`-potential) + signed Bochner Step 1 & (R2):
    (hτ_le : τ ≤ (2 : ENNReal) • μ)
    (hτ_Icc : τ (Set.Icc a_lo b_hi) = 1)
    (hpot : ∀ z : ℝ, ∫⁻ w : ℝ, GoodSubmeasure.logNegE ‖(z : ℂ) - (w : ℂ)‖ ∂τ ≤ ENNReal.ofReal L)
    (f g Δ S_s D_reg : Fin K → ℝ → ℝ)
    (hf_meas : ∀ k, Measurable (f k)) (hg_meas : ∀ k, Measurable (g k))
    (hΔ_int_able : ∀ k, Integrable (Δ k) μ)
    (hS_int_able : ∀ k, Integrable (S_s k) μ)
    (hf_eq : ∀ k x, f k x = Δ k x + S_s k x)
    (hΔ_nn : ∀ k x, 0 ≤ Δ k x) (hD_nn : ∀ k x, 0 ≤ D_reg k x)
    (hSD_eq : ∀ k x, S_s k x + D_reg k x =
      ∑ i ∈ F_star.filter (fun i => (2 : ℝ) ^ (k : ℕ) * T < Theorem42.tVal (a i)),
        a i * regularizedConstraint (Z i) (ℓ i)
          (r₀ * Real.exp (-((2 : ℝ) ^ (k : ℕ) * T) / β)) H x)
    (hS_adm : ∀ k, 0 ≤ ∫ x, S_s k x ∂μ)
    (hf_int : ∀ k, ∫ x, (Δ k x + S_s k x) ∂μ ≤ deltaT)
    (hR2_int : ∀ k : Fin K,
      ∫⁻ x in Set.Icc a_lo b_hi, GoodSubmeasure.logNegE |g k x| ∂τ ≤
        ENNReal.ofReal (C₂ *
          ((∑ i ∈ F_star.filter (fun i => Theorem42.tVal (a i) ≤ (2 : ℝ) ^ (k : ℕ) * T),
              ((Z i).card : ℝ)) + 1)))
    (P_poles P_pos P_neg : Fin K → Finset ℝ)
    (hpoles : ∀ k : Fin K, ((P_poles k).card : ℝ) ≤
      ∑ i ∈ F_star.filter (fun i => Theorem42.tVal (a i) ≤ (2 : ℝ) ^ (k : ℕ) * T), ((Z i).card : ℝ))
    (hpos : ∀ k : Fin K, ((P_pos k).card : ℝ) ≤
      C₂ * ((∑ i ∈ F_star.filter (fun i => Theorem42.tVal (a i) ≤ (2 : ℝ) ^ (k : ℕ) * T),
        ((Z i).card : ℝ)) + 1))
    (hneg : ∀ k : Fin K, ((P_neg k).card : ℝ) ≤
      C₂ * ((∑ i ∈ F_star.filter (fun i => Theorem42.tVal (a i) ≤ (2 : ℝ) ^ (k : ℕ) * T),
        ((Z i).card : ℝ)) + 1))
    (hf_reg : ∀ k : Fin K, ∀ u v : ℝ, a_lo ≤ u → v ≤ b_hi →
      (∀ q ∈ P_poles k ∪ P_pos k ∪ P_neg k, q ∉ Set.Ioo u v) →
      ContinuousOn (f k) (Set.Ioo u v) ∧ ContinuousOn (g k) (Set.Ioo u v) ∧
      (∀ t ∈ Set.Ioo u v, HasDerivAt (f k) (g k t) t) ∧
      (∀ t ∈ Set.Ioo u v,
        g k t ≠ Real.exp (-((2 : ℝ) ^ (k : ℕ) * T) / 4) ∧
        g k t ≠ -Real.exp (-((2 : ℝ) ^ (k : ℕ) * T) / 4)))
    (hT_large : 2 ≤ min (1 / (16 * C₂)) (1 / (32 * L * (C₂ + 1))) * T)
    (hT_step1 : ∀ k : Fin K,
      let s := (2 : ℝ) ^ (k : ℕ) * T
      let E₀ := (8 * (max (Real.log (1 / r₀)) (2 / β) * (2 * (1 + C₁) * C₀ + 1))) /
        (min (1 / (16 * C₂)) (1 / (32 * L * (C₂ + 1))) * (K : ℝ))
      2 * deltaT +
        4 * ((2 + 2 * C₁ + Real.log (1 / r₀) + s / β) / E₀) * Real.exp (-s) *
          (Real.log (1 / r₀) + s / β) +
        4 * (1 + C₁) * Real.exp (-s) ≤ (1 / 4) * Real.exp (-s / 2)) :
    TraceEmbedding.energy μ + 2 * H ≤
      (8 * (max (Real.log (1 / r₀)) (2 / β) * (2 * (1 + C₁) * C₀ + 1))) /
        (min (1 / (16 * C₂)) (1 / (32 * L * (C₂ + 1))) * (K : ℝ)) := by
  set E₀ := (8 * (max (Real.log (1 / r₀)) (2 / β) * (2 * (1 + C₁) * C₀ + 1))) /
    (min (1 / (16 * C₂)) (1 / (32 * L * (C₂ + 1))) * (K : ℝ))
  by_cases hE_le : TraceEmbedding.energy μ + 2 * H ≤ E₀
  · exact hE_le
  push Not at hE_le
  have hr₀_le1 : r₀ ≤ 1 := le_trans hr₀1 (Real.exp_le_one_iff.mpr (by norm_num))
  have hc₁_pos : 0 < min (1 / (16 * C₂)) (1 / (32 * L * (C₂ + 1))) :=
    lt_min (by positivity) (by positivity)
  have hlog_ge1 : 1 ≤ Real.log (1 / r₀) := by
    have h1 : Real.exp 1 ≤ 1 / r₀ := by
      rw [le_div_iff₀ hr₀0]
      have := mul_le_mul_of_nonneg_left hr₀1 (le_of_lt (Real.exp_pos 1))
      rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero] at this
    have := Real.log_le_log (Real.exp_pos 1) h1
    rwa [Real.log_exp] at this
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hE₀_pos : 0 < E₀ := by
    have hmax : 0 < max (Real.log (1 / r₀)) (2 / β) :=
      lt_of_lt_of_le zero_lt_one (le_trans hlog_ge1 (le_max_left _ _))
    have hK₃ : 0 < max (Real.log (1 / r₀)) (2 / β) * (2 * (1 + C₁) * C₀ + 1) := by positivity
    dsimp only [E₀]; positivity
  -- Derive `hfs_tail` for every dyadic scale `s_k = 2^k T` via `step1_deleted_mass` + `step1_fs_L1_bound`!
  have hfs_tail : ∀ k : Fin K,
      τ {x ∈ Set.Icc a_lo b_hi | Real.exp (-((2 : ℝ) ^ (k : ℕ) * T) / 2) < |f k x|} ≤
        ENNReal.ofReal (1 / 4) := by
    intro k
    set s_k := (2 : ℝ) ^ (k : ℕ) * T
    set S_del := F_star.filter (fun i => s_k < Theorem42.tVal (a i))
    set r_s := r₀ * Real.exp (-s_k / β)
    have hS_sub : S_del ⊆ F_star := Finset.filter_subset _ F_star
    have hs_pos : 0 < s_k := by positivity
    have hs_nn : 0 ≤ s_k := le_of_lt hs_pos
    have hr_s_pos : 0 < r_s := mul_pos hr₀0 (Real.exp_pos _)
    have hr_s_le : r_s ≤ r₀ := by
      have hexp : Real.exp (-s_k / β) ≤ 1 := Real.exp_le_one_iff.mpr (by
        rw [neg_div, neg_nonpos]; exact div_nonneg hs_nn (le_of_lt hβ))
      exact mul_le_of_le_one_right (le_of_lt hr₀0) hexp
    have hr_s_le1 : r_s ≤ 1 := le_trans hr_s_le hr₀_le1
    have ha_small : ∀ i ∈ S_del, a i ≤ Real.exp (-s_k) := by
      intro i hi
      have hiF := hS_sub hi
      have hst : s_k < Theorem42.tVal (a i) := (Finset.mem_filter.mp hi).2
      have hai_pos : 0 < a i := ha_pos i hiF
      have hlog_eq : Theorem42.tVal (a i) = Real.log (1 / a i) := by
        unfold Theorem42.tVal at hst ⊢
        rcases le_or_gt (Real.log (1 / a i)) 0 with hle | hlt
        · rw [max_eq_left hle] at hst; linarith
        · exact max_eq_right (le_of_lt hlt)
      rw [hlog_eq] at hst
      have hexp_le : Real.exp s_k ≤ 1 / a i := by
        have h1 := Real.exp_le_exp.mpr (le_of_lt hst)
        rwa [Real.exp_log (one_div_pos.mpr hai_pos)] at h1
      have ha_inv : a i ≤ (Real.exp s_k)⁻¹ := by
        have h1 : a i = (1 / a i)⁻¹ := by rw [one_div, inv_inv]
        rw [h1]
        exact inv_anti₀ (Real.exp_pos _) hexp_le
      rwa [← Real.exp_neg] at ha_inv
    have hdeltaT_s : deltaT ≤ Real.exp (-s_k) := by
      have hs_4T2 : s_k ≤ 4 * T ^ 2 := by
        have := hs_le_T2 k
        nlinarith [sq_nonneg T]
      exact le_trans hdeltaT (Real.exp_le_exp.mpr (by linarith))
    -- Apply `Theorem42.step1_deleted_mass` to `S_del`:
    let d_del : ι → ℝ := fun i => ((Z i).card : ℝ)
    let intHr_del : ι → ℝ := fun i => ∫ x : ℝ, regularizedConstraint (Z i) (ℓ i) r_s H x ∂μ
    let f_del : ι → Measure ℂ := fun i => blockCircleMeasure (Z i) r_s
    set M_s := ∑ i ∈ S_del, a i * d_del i
    have hM_s_nn : 0 ≤ M_s := Finset.sum_nonneg fun i hi =>
      mul_nonneg (le_of_lt (ha_pos i (hS_sub hi))) (Nat.cast_nonneg _)
    have ha_del_nn : ∀ i ∈ S_del, 0 ≤ a i := fun i hi => le_of_lt (ha_pos i (hS_sub hi))
    have hweighted_del := LogMixture.weighted (TraceEmbedding.emb μ) hμ_tail
      (TraceEmbedding.emb_good hμ_good) (s := S_del) (w := a) (f := f_del)
      ha_del_nn
      (fun i _ => blockCircleMeasure_isFinite (Z i) r_s)
      (fun i _ => blockCircleMeasure_nullSingleton (Z i) hr_s_pos)
      (fun i _ => blockCircleMeasure_tail_int (Z i) r_s)
      (fun i _ => blockCircleMeasure_mixed_good (TraceEmbedding.emb μ) hμ_first (Z i) hr_s_pos)
      (fun i _ j _ => blockCircleMeasure_pair_good (Z i) (Z j) hr_s_pos hr_s_pos)
      (M := M_s) (Finset.sum_congr rfl fun i _ => by dsimp only [f_del]; rw [blockCircleMeasure_real_univ])
    rw [TraceEmbedding.emb_energy μ] at hweighted_del
    set I_cross_del := ∑ i ∈ S_del, a i * LogKernel.energy (TraceEmbedding.emb μ) (f_del i)
    set I_σ_del := ∑ i ∈ S_del, ∑ j ∈ S_del, a i * a j * LogKernel.energy (f_del i) (f_del j)
    set I_diff_del := 2 * M_s * I_cross_del - M_s ^ 2 * TraceEmbedding.energy μ - I_σ_del
    have hdiff_nn_del : 0 ≤ I_diff_del := by dsimp only [I_diff_del]; linarith
    have hself_del : -(∑ i ∈ S_del, a i ^ 2 * d_del i * Real.log (1 / r_s)) ≤
        I_σ_del + 2 * M_s * (∑ j ∈ S_del, a j * ℓ j) :=
      MasterCircle.circle_self_energy_bound S_del a d_del ℓ (fun _ => r_s)
        (fun i j => LogKernel.energy (f_del i) (f_del j))
        ha_del_nn (fun _ _ => hr_s_pos)
        (fun i hi j hj hij =>
          blockCircleMeasure_hoff_of_sep1 (Z i) (Z j) hr_s_pos hr_s_pos
            (hdisj i (hS_sub hi) j (hS_sub hj) hij) (hsep1 i (hS_sub hi) j (hS_sub hj) hij))
        (fun i hi =>
          blockCircleMeasure_hdiag_of_sep2 (Z i) hr_s_pos (hsep2 i (hS_sub hi)))
    have hfub_del : I_cross_del + (∑ j ∈ S_del, a j * ℓ j) =
        (∑ i ∈ S_del, a i * intHr_del i) - H * M_s := by
      simpa only [f_del, blockCircleMeasure_real_univ] using
        blockCircleMeasure_fubini_identity S_del μ hμ_first a ℓ (fun _ => r_s) Z H
          (fun _ _ => hr_s_pos)
    have hR1_del : ∑ i ∈ S_del, a i * intHr_del i ≤ deltaT + C₁ * r_s ^ β :=
      hR1 S_del hS_sub r_s hr_s_pos hr_s_le
    have hMsE : M_s * (TraceEmbedding.energy μ + 2 * H) ≤
        (2 + 2 * C₁ + Real.log (1 / r₀) + s_k / β) * Real.exp (-s_k) :=
      Theorem42.step1_deleted_mass S_del a d_del intHr_del hr₀0 hr₀_le1 hβ hC₁ hs_nn hdeltaT_s
        (le_of_lt hE) rfl (fun i hi => ha_pos i (hS_sub hi))
        (fun i _ => Nat.cast_nonneg _) ha_small hR1_del hdiff_nn_del rfl hself_del hfub_del
    have hMs_ub : M_s ≤ ((2 + 2 * C₁ + Real.log (1 / r₀) + s_k / β) / E₀) * Real.exp (-s_k) := by
      have h1 : M_s * E₀ ≤ M_s * (TraceEmbedding.energy μ + 2 * H) :=
        mul_le_mul_of_nonneg_left (le_of_lt hE_le) hM_s_nn
      have h2 : M_s * E₀ ≤ (2 + 2 * C₁ + Real.log (1 / r₀) + s_k / β) * Real.exp (-s_k) :=
        le_trans h1 hMsE
      calc M_s = (M_s * E₀) / E₀ := by field_simp [ne_of_gt hE₀_pos]
        _ ≤ ((2 + 2 * C₁ + Real.log (1 / r₀) + s_k / β) * Real.exp (-s_k)) / E₀ :=
            div_le_div_of_nonneg_right h2 (le_of_lt hE₀_pos)
        _ = ((2 + 2 * C₁ + Real.log (1 / r₀) + s_k / β) / E₀) * Real.exp (-s_k) := by ring
    -- Apply `Theorem42IntervalSplit.step1_fs_L1_bound` and `step1_hfs_tail_from_markov`:
    have hlog_eq : Real.log (1 / r_s) = Real.log (1 / r₀) + s_k / β := by
      have h1 : 1 / r_s = (1 / r₀) * Real.exp (s_k / β) := by
        dsimp only [r_s]
        rw [one_div, mul_inv, show (-s_k / β) = -(s_k / β) by ring, Real.exp_neg, inv_inv, one_div]
      rw [h1, Real.log_mul (ne_of_gt (one_div_pos.mpr hr₀0)) (ne_of_gt (Real.exp_pos _)),
          Real.log_exp]
    have hlog_nn : 0 ≤ Real.log (1 / r_s) := Real.log_nonneg ((one_le_div hr_s_pos).mpr hr_s_le1)
    have hSD_int : Integrable
        (fun x : ℝ => ∑ i ∈ S_del, a i * regularizedConstraint (Z i) (ℓ i) r_s H x) μ :=
      integrable_finsetSum S_del fun i _ =>
        (regularizedConstraint_integrable μ hμ_first (Z i) (ℓ i) hr_s_pos H).const_mul (a i)
    have hD_eq_fun : D_reg k = fun x : ℝ =>
        (∑ i ∈ S_del, a i * regularizedConstraint (Z i) (ℓ i) r_s H x) - S_s k x := by
      ext x; linarith [hSD_eq k x]
    have hD_int_able : Integrable (D_reg k) μ := by
      rw [hD_eq_fun]; exact hSD_int.sub (hS_int_able k)
    have hf_int_able : Integrable (fun x => Δ k x + S_s k x) μ :=
      (hΔ_int_able k).add (hS_int_able k)
    have hSD_integral_eq :
        ∫ x : ℝ, (∑ i ∈ S_del, a i * regularizedConstraint (Z i) (ℓ i) r_s H x) ∂μ =
          ∑ i ∈ S_del, a i * intHr_del i := by
      rw [integral_finsetSum S_del fun i _ =>
        (regularizedConstraint_integrable μ hμ_first (Z i) (ℓ i) hr_s_pos H).const_mul (a i)]
      refine Finset.sum_congr rfl fun i _ => integral_const_mul _ _
    have hD_integral_le : ∫ x : ℝ, D_reg k x ∂μ ≤ (1 + C₁) * Real.exp (-s_k) := by
      have hsub_int : ∫ x : ℝ, D_reg k x ∂μ =
          (∫ x : ℝ, (∑ i ∈ S_del, a i * regularizedConstraint (Z i) (ℓ i) r_s H x) ∂μ) -
            ∫ x : ℝ, S_s k x ∂μ := by
        rw [hD_eq_fun, integral_sub hSD_int (hS_int_able k)]
      have hR1_exp : ∑ i ∈ S_del, a i * intHr_del i ≤ (1 + C₁) * Real.exp (-s_k) := by
        have hr_rpow : r_s ^ β ≤ Real.exp (-s_k) := by
          have hr0_rpow : r₀ ^ β ≤ 1 := Real.rpow_le_one (le_of_lt hr₀0) hr₀_le1 (le_of_lt hβ)
          have hexp_rpow : (Real.exp (-s_k / β)) ^ β = Real.exp (-s_k) := by
            rw [← Real.exp_mul]; congr 1; field_simp [ne_of_gt hβ]
          calc r_s ^ β = r₀ ^ β * (Real.exp (-s_k / β)) ^ β :=
                Real.mul_rpow (le_of_lt hr₀0) (le_of_lt (Real.exp_pos _))
            _ = r₀ ^ β * Real.exp (-s_k) := by rw [hexp_rpow]
            _ ≤ 1 * Real.exp (-s_k) :=
                mul_le_mul_of_nonneg_right hr0_rpow (le_of_lt (Real.exp_pos _))
            _ = Real.exp (-s_k) := one_mul _
        calc ∑ i ∈ S_del, a i * intHr_del i ≤ deltaT + C₁ * r_s ^ β := hR1_del
          _ ≤ Real.exp (-s_k) + C₁ * Real.exp (-s_k) := by
              linarith [mul_le_mul_of_nonneg_left hr_rpow hC₁]
          _ = (1 + C₁) * Real.exp (-s_k) := by ring
      linarith [hS_adm k, hSD_integral_eq]
    have hS_lower : ∀ x : ℝ, -(M_s * Real.log (1 / r_s)) ≤ S_s k x + D_reg k x := by
      intro x
      rw [hSD_eq k x]
      exact regularizedConstraint_lower S_del a ℓ Z hr_s_pos hH ha_del_nn
        (fun i hi => hℓ_nn i (hS_sub hi)) x
    have hL1 := Theorem42IntervalSplit.step1_fs_L1_bound μ τ (a := a_lo) (b := b_hi)
      hM_s_nn hlog_nn hdeltaT_nn (by positivity : 0 ≤ (1 + C₁) * Real.exp (-s_k))
      hτ_le measure_univ (hf_eq k) (hΔ_nn k) (hD_nn k) hS_lower
      hf_int_able hD_int_able (hf_int k) hD_integral_le
    have hsmall_k : 2 * deltaT + 4 * M_s * Real.log (1 / r_s) + 4 * ((1 + C₁) * Real.exp (-s_k)) ≤
        (1 / 4) * Real.exp (-s_k / 2) := by
      have hterm : 4 * M_s * Real.log (1 / r_s) ≤
          4 * (((2 + 2 * C₁ + Real.log (1 / r₀) + s_k / β) / E₀) * Real.exp (-s_k)) *
            (Real.log (1 / r₀) + s_k / β) := by
        have h1 := mul_le_mul_of_nonneg_right hMs_ub hlog_nn
        rw [hlog_eq] at h1 ⊢
        linarith
      have hstep : 2 * deltaT +
          4 * ((2 + 2 * C₁ + Real.log (1 / r₀) + s_k / β) / E₀) * Real.exp (-s_k) *
            (Real.log (1 / r₀) + s_k / β) +
          4 * (1 + C₁) * Real.exp (-s_k) ≤ (1 / 4) * Real.exp (-s_k / 2) := hT_step1 k
      linarith
    exact Theorem42IntervalSplit.step1_hfs_tail_from_markov τ (hf_meas k) hL1 hsmall_k
  -- Restrict to `A = {i ∈ F_star | tVal (a i) ≤ T²}` and call `concrete_theorem_4_2_raw_R1_R2`:
  set A := F_star.filter (fun i => Theorem42.tVal (a i) ≤ T ^ 2)
  have hA_sub : A ⊆ F_star := Finset.filter_subset _ F_star
  have hA_filter_eq : ∀ k : Fin K,
      A.filter (fun i => Theorem42.tVal (a i) ≤ (2 : ℝ) ^ (k : ℕ) * T) =
        F_star.filter (fun i => Theorem42.tVal (a i) ≤ (2 : ℝ) ^ (k : ℕ) * T) := by
    intro k
    ext i
    simp only [A, Finset.mem_filter]
    constructor
    · rintro ⟨⟨hiF, _⟩, hle⟩; exact ⟨hiF, hle⟩
    · rintro ⟨hiF, hle⟩; exact ⟨⟨hiF, le_trans hle (hs_le_T2 k)⟩, hle⟩
  let r : ι → ℝ := fun i => r₀ * Real.exp (-2 * Theorem42.tVal (a i) / β)
  let f_blk : ι → Measure ℂ := fun i => blockCircleMeasure (Z i) (r i)
  let intHr : ι → ℝ := fun i => ∫ x : ℝ, regularizedConstraint (Z i) (ℓ i) (r i) H x ∂μ
  have hr : ∀ i ∈ A, 0 < r i := fun i _ => mul_pos hr₀0 (Real.exp_pos _)
  have hbudget_A : ∑ i ∈ A, a i * (f_blk i).real Set.univ ≤ C₀ := by
    calc ∑ i ∈ A, a i * (f_blk i).real Set.univ
        = ∑ i ∈ A, a i * ((Z i).card : ℝ) := by
          refine Finset.sum_congr rfl fun i _ => by dsimp only [f_blk]; rw [blockCircleMeasure_real_univ]
      _ ≤ ∑ i ∈ F_star, a i * ((Z i).card : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hA_sub fun i hi _ =>
            mul_nonneg (le_of_lt (ha_pos i hi)) (Nat.cast_nonneg _)
      _ ≤ C₀ := hbudget
  have hoff_A : ∀ i ∈ A, ∀ j ∈ A, i ≠ j →
      -((f_blk j).real Set.univ * ℓ i + (f_blk i).real Set.univ * ℓ j) ≤
        LogKernel.energy (f_blk i) (f_blk j) := by
    intro i hi j hj hij
    dsimp only [f_blk]
    rw [blockCircleMeasure_real_univ, blockCircleMeasure_real_univ]
    exact blockCircleMeasure_hoff_of_sep1 (Z i) (Z j) (hr i hi) (hr j hj)
      (hdisj i (hA_sub hi) j (hA_sub hj) hij) (hsep1 i (hA_sub hi) j (hA_sub hj) hij)
  have hdiag_A : ∀ i ∈ A,
      -2 * (f_blk i).real Set.univ * ℓ i + (f_blk i).real Set.univ * Real.log (r i) ≤
        LogKernel.energy (f_blk i) (f_blk i) := by
    intro i hi
    dsimp only [f_blk]
    rw [blockCircleMeasure_real_univ]
    exact blockCircleMeasure_hdiag_of_sep2 (Z i) (hr i hi) (hsep2 i (hA_sub hi))
  have hR1_single : ∀ i ∈ A, a i * intHr i ≤ deltaT + C₁ * (r i) ^ β := by
    intro i hi
    have hr_le : r i ≤ r₀ := by
      have ht0 : 0 ≤ Theorem42.tVal (a i) := le_max_left _ _
      have hexp : Real.exp (-2 * Theorem42.tVal (a i) / β) ≤ 1 := Real.exp_le_one_iff.mpr (by
        rw [show (-2 * Theorem42.tVal (a i) / β) = -(2 * Theorem42.tVal (a i) / β) by ring, neg_nonpos]
        exact div_nonneg (mul_nonneg (by norm_num) ht0) (le_of_lt hβ))
      exact mul_le_of_le_one_right (le_of_lt hr₀0) hexp
    have hsing := hR1 {i} (Finset.singleton_subset_iff.mpr (hA_sub hi)) (r i) (hr i hi) hr_le
    simpa [intHr] using hsing
  have hP_card : ∀ k : Fin K,
      ((P_poles k ∪ P_pos k ∪ P_neg k).card : ℝ) + 1 ≤
        (2 * C₂ + 2) *
          ((∑ i ∈ A.filter (fun i => Theorem42.tVal (a i) ≤ (2 : ℝ) ^ (k : ℕ) * T),
              (f_blk i).real Set.univ) + 1) := by
    intro k
    have hDs_nn : 0 ≤ ∑ i ∈ A.filter (fun i => Theorem42.tVal (a i) ≤ (2 : ℝ) ^ (k : ℕ) * T),
        ((Z i).card : ℝ) := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
    have hp := Theorem42IntervalSplit.step3a_P_card_from_raw_R2 (le_of_lt hC₂)
      (by
        simpa only [f_blk, blockCircleMeasure_real_univ] using hDs_nn)
      (P_poles k) (P_pos k) (P_neg k)
      (by rw [hA_filter_eq k]; exact hpoles k)
      (by rw [hA_filter_eq k]; exact hpos k)
      (by rw [hA_filter_eq k]; exact hneg k)
    simpa only [f_blk, blockCircleMeasure_real_univ] using hp
  exact concrete_theorem_4_2_raw_R1_R2 A μ τ hμ_tail hμ_good a ℓ intHr f_blk
    hK hT hT8 hr₀0 hr₀1 hβ hC₀ hC₁ hC₂ hL hdeltaT hE
    (fun i hi => ha_pos i (hA_sub hi))
    (fun i hi => by simpa only [f_blk, blockCircleMeasure_real_univ] using hZ_ne i (hA_sub hi))
    (fun i hi => (Finset.mem_filter.mp hi).2)
    hbudget_A
    (fun i _ => blockCircleMeasure_isFinite (Z i) (r i))
    (fun i hi => blockCircleMeasure_nullSingleton (Z i) (hr i hi))
    (fun i _ => blockCircleMeasure_tail_int (Z i) (r i))
    (fun i hi => blockCircleMeasure_mixed_good (TraceEmbedding.emb μ) hμ_first (Z i) (hr i hi))
    (fun i hi j hj => blockCircleMeasure_pair_good (Z i) (Z j) (hr i hi) (hr j hj))
    hoff_A hdiag_A
    (blockCircleMeasure_fubini_identity A μ hμ_first
      (fun i => (Real.log (1 / r₀) + 2 * Theorem42.tVal (a i) / β)⁻¹) ℓ r Z H hr)
    hR1_single hτ_Icc hpot f g (fun k => P_poles k ∪ P_pos k ∪ P_neg k)
    hg_meas hfs_tail
    (fun k => by
      have h1 := hR2_int k
      rw [← hA_filter_eq k] at h1
      simpa only [f_blk, blockCircleMeasure_real_univ] using h1)
    hP_card hf_reg hT_large

#print axioms blockCircleMeasure_pair_energy
#print axioms blockCircleMeasure_hoff_of_sep1
#print axioms blockCircleMeasure_hdiag_of_sep2
#print axioms regularizedConstraint_lower
#print axioms blockCircleMeasure_fubini_single
#print axioms blockCircleMeasure_fubini_identity
#print axioms concrete_circle_master_inequality
#print axioms exists_T0_thresholds
#print axioms concrete_circle_theorem_4_2_full

end ConcreteMasterCircle
