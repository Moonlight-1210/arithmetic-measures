import RootSplitMeasure

/-! Energy identification of the remainder. We use u_n = peak_n + 1/(n+1)
so the exponential cutoff is well-defined even if all weights vanish.
The hypotheses are compared directly to (7) and (8) in AnalyticFaces. -/

noncomputable section
open MeasureTheory Filter Finset Real LogKernel
open scoped Topology Classical ENNReal BoundedContinuousFunction

namespace RootSplit
variable {ι : Type*} {a : ℕ → ι → ℝ} {β H : ι → ℝ} {C : ℝ}
  {Z : ι → FiniteMeasure ℂ}

def scale (m : ℝ) (μ : Measure ℂ) : Measure ℂ := ENNReal.ofReal m • μ

instance scale_finite (m : ℝ) (μ : Measure ℂ) [IsFiniteMeasure μ] :
    IsFiniteMeasure (scale m μ) := by
  constructor
  rw [scale,Measure.smul_apply,smul_eq_mul]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)

instance scale_atomless (m : ℝ) (μ : Measure ℂ) [NullSingletonClass μ] :
    NullSingletonClass (scale m μ) := by
  constructor
  intro x
  simp [scale,Measure.smul_apply]

theorem scale_cancel {m : ℝ} (hm : 0 < m) {μ ν : Measure ℂ}
    (h : scale m μ = scale m ν) : μ = ν := by
  have he := congrArg (fun w : Measure ℂ => (ENNReal.ofReal m)⁻¹ • w) h
  have hz : ENNReal.ofReal m ≠ 0 := (ENNReal.ofReal_pos.mpr hm).ne'
  simpa only [scale,smul_smul,ENNReal.inv_mul_cancel hz ENNReal.ofReal_ne_top,one_smul] using he

theorem scale_tests (μ : Measure ℂ) {M : ℕ → ℝ} {m : ℝ}
    (hn : ∀ n, 0 ≤ M n) (hm : Tendsto M atTop (𝓝 m)) :
    Tests (fun n => scale (M n) μ) (scale m μ) := by
  intro k w
  have h : 0 ≤ m := ge_of_tendsto hm (Eventually.of_forall hn)
  simp only [scale,integral_smul_measure,ENNReal.toReal_ofReal (hn _),
      ENNReal.toReal_ofReal h,smul_eq_mul]
  exact hm.mul_const _

/-- Vanishing error on the bounded monomial tests seen by the gap lemma. -/
def Blur (b : ℕ → Measure ℂ) (r : ℕ → FiniteMeasure ℂ) : Prop :=
  ∀ (k : ℕ) (w : Fin k → Fin 6), Tendsto (fun n =>
    (∫ x, mon w x ∂b n) - (∫ x, mon w x ∂(r n : Measure ℂ))) atTop (𝓝 0)

theorem Blur.tests {b : ℕ → Measure ℂ} {r : ℕ → FiniteMeasure ℂ} {ρ : FiniteMeasure ℂ}
    (hb : Blur b r) (hr : Tendsto r atTop (𝓝 ρ)) : Tests b ρ := by
  intro k w
  simpa only [sub_add_cancel,zero_add] using (hb k w).add (tests_of_weak hr k w)

def envelope (a : ℕ → ι → ℝ) (β : ι → ℝ) (n : ℕ) : ℝ :=
  peak a β n + 1 / ((n:ℝ)+1)

def time (a : ℕ → ι → ℝ) (β : ι → ℝ) (n : ℕ) : ℝ :=
  1 + (√(envelope a β n))⁻¹

def cutoff (a : ℕ → ι → ℝ) (β : ι → ℝ) (n : ℕ) : ℝ :=
  exp (-time a β n)

def diagonalCost (a : ℕ → ι → ℝ) (β : ι → ℝ) (Z : ι → FiniteMeasure ℂ) (n : ℕ) : ℝ :=
  ∑' i, (rest a β n i)^2 * degree Z i

namespace Budget
variable (B : Budget a β (degree Z) H C)
include B

def massAt (n : ℕ) := (B.remainder n : Measure ℂ).real Set.univ
def residualMass (ρ : FiniteMeasure ℂ) := (B.diffuse ρ : Measure ℂ).real Set.univ

theorem massAt_nonneg (n : ℕ) : 0 ≤ B.massAt n := measureReal_nonneg

theorem massAt_eq (n : ℕ) : B.massAt n = ∑' i, rest a β n i * degree Z i := by
  change (roots Z (rest a β n)).real Set.univ = _
  rw [measureReal_def, roots_apply (B.rest_nonneg n) (B.rest_summable n) MeasurableSet.univ]
  exact ENNReal.toReal_ofReal (tsum_nonneg fun i => mul_nonneg (B.rest_nonneg n i)
    (B.d_nonneg i))

theorem massAt_limit {ρ : FiniteMeasure ℂ} (hρ : Tendsto B.whole atTop (𝓝 ρ)) :
    Tendsto B.massAt atTop (𝓝 (B.residualMass ρ)) := by
  have ht := FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp
    (B.remainder_weak hρ) (BoundedContinuousFunction.const ℂ (1:ℝ))
  simp only [BoundedContinuousFunction.const_apply,integral_const,smul_eq_mul,mul_one] at ht
  exact ht

theorem envelope_pos (n : ℕ) : 0 < envelope a β n :=
  add_pos_of_nonneg_of_pos (B.peak_nonneg n) (by positivity)

theorem envelope_limit : Tendsto (envelope a β) atTop (𝓝 0) := by
  have h := B.peak_limit.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ))
  rw [add_zero] at h
  exact h

theorem cutoff_limit : Tendsto (cutoff a β) atTop (𝓝 0) := by
  have hs : Tendsto (fun n => √(envelope a β n)) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,Eventually.of_forall fun n =>
      Real.sqrt_pos.mpr (B.envelope_pos n)⟩
    simpa only [Real.sqrt_zero] using B.envelope_limit.sqrt
  have hi := tendsto_inv_nhdsGT_zero.comp hs
  have ht : Tendsto (fun n => -time a β n) atTop atBot := by
    apply tendsto_atBot.mpr
    intro b
    filter_upwards [hi.eventually (eventually_ge_atTop (-b))] with n hn
    change -b ≤ (√(envelope a β n))⁻¹ at hn
    unfold time
    linarith
  exact Real.tendsto_exp_atBot.comp ht

theorem diagonal_bound (n : ℕ) :
    diagonalCost a β Z n ≤ envelope a β n * B.massAt n := by
  rw [B.massAt_eq,← tsum_mul_left]
  have hs := (B.rest_summable n).mul_left (envelope a β n)
  have ht : ∀ i, rest a β n i ^ 2 * degree Z i ≤
      envelope a β n * (rest a β n i * degree Z i) := by
    intro i
    rw [pow_two,← mul_assoc (envelope a β n)]
    have he : rest a β n i ≤ envelope a β n := by
      refine (B.rest_le_peak n i).trans ?_
      unfold envelope
      exact le_add_of_nonneg_right (by positivity)
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right he (B.rest_nonneg n i)) (B.d_nonneg i)
  exact (hs.of_nonneg_of_le (fun i => mul_nonneg (sq_nonneg _) (B.d_nonneg i)) ht).tsum_le_tsum ht hs

theorem weighted_diagonal_bound (n : ℕ) :
    time a β n * diagonalCost a β Z n ≤
      (envelope a β n + √(envelope a β n)) * B.massAt n := by
  have hpos := B.envelope_pos n
  have hh : 0 < √(envelope a β n) := sqrt_pos.mpr hpos
  have ht : 0 ≤ time a β n := by unfold time; positivity
  refine (mul_le_mul_of_nonneg_left (B.diagonal_bound n) ht).trans ?_
  rw [← mul_assoc]
  apply le_of_eq
  congr 1
  unfold time
  rw [add_mul,one_mul]
  congr 1
  field_simp
  exact (Real.sq_sqrt hpos.le).symm


/-- Assumptions on the smoothing step of the exact, unaltered remainder.
In (8), T n stands for the sum of the weighted truncated potentials.
The cutoff is exp(-time) and the circle radius is its square. -/
structure Smoothed (B : Budget a β (degree Z) H C) (μ : Measure ℂ) (E : ℝ)
    (σ : ℕ → Measure ℂ) (δ T : ℕ → ℝ) (L : ℝ) : Prop where
  regular : ∀ n, RegularPair (scale (B.massAt n) μ) (σ n)
  close : Blur σ B.remainder
  nonneg : 0 ≤ E
  error : Tendsto δ atTop (𝓝 0)
  dual : ∀ n, T n ≤ δ n + L * cutoff a β n
  energy : ∀ n, gap (scale (B.massAt n) μ) (σ n) + (B.massAt n)^2 * E ≤
    2 * B.massAt n * T n + 2 * time a β n * diagonalCost a β Z n

variable {ρ : FiniteMeasure ℂ} {μ : Measure ℂ} [IsFiniteMeasure μ] [NullSingletonClass μ]
  {σ : ℕ → Measure ℂ} [∀ n, IsFiniteMeasure (σ n)] [∀ n, NullSingletonClass (σ n)]
  {δ T : ℕ → ℝ} {L E : ℝ}

/-- Identification of the genuine residual weak limit via the logarithmic
kernel. The limiting measure need not have a priori finite energy. -/
theorem identify_remainder (hρ : Tendsto B.whole atTop (𝓝 ρ))
    (h : Smoothed B μ E σ δ T L) :
    scale (B.residualMass ρ) μ = (B.diffuse ρ : Measure ℂ) ∧ B.residualMass ρ * E = 0 := by
  let U := fun n => 2 * B.massAt n * (δ n + L * cutoff a β n)
    + 2 * ((envelope a β n + √(envelope a β n)) * B.massAt n)
  have hm := B.massAt_limit hρ
  have ht : Tendsto U atTop (𝓝 0) := by
    have h' := ((hm.const_mul 2).mul (h.error.add (B.cutoff_limit.const_mul L))).add
      (((B.envelope_limit.add B.envelope_limit.sqrt).mul hm).const_mul 2)
    simp only [Real.sqrt_zero,mul_zero,zero_add,zero_mul] at h'
    exact h'
  have hcost : ∀ n, gap (scale (B.massAt n) μ) (σ n) + (B.massAt n)^2 * E ≤ U n := by
    intro n
    apply (h.energy n).trans
    apply add_le_add
    · exact mul_le_mul_of_nonneg_left (h.dual n) (mul_nonneg (by norm_num) (B.massAt_nonneg n))
    · rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (B.weighted_diagonal_bound n) (by norm_num)
  exact LogKernel.diffuse_limit (fun n => scale (B.massAt n) μ) σ h.regular
    (scale_tests μ B.massAt_nonneg hm) (h.close.tests (B.remainder_weak hρ))
    h.nonneg ht hm hcost

/-- Formula (9), with the same residual mass, for any admissible target. -/
theorem root_decomposition (hρ : Tendsto B.whole atTop (𝓝 ρ))
    (h : Smoothed B μ E σ δ T L) :
    0 ≤ B.residualMass ρ ∧
    (ρ : Measure ℂ) = roots Z β + ENNReal.ofReal (B.residualMass ρ) • μ ∧
    B.residualMass ρ * E = 0 := by
  obtain ⟨he,hE⟩ := B.identify_remainder hρ h
  refine ⟨measureReal_nonneg,?_,hE⟩
  change (ρ : Measure ℂ) = (B.limitAtoms : Measure ℂ) + scale (B.residualMass ρ) μ
  rw [he,B.limit_split hρ]

/-- The target identified by a positive residual mass is unique. The two
targets may use different circle approximations and different dual errors. -/
theorem unique_target (hρ : Tendsto B.whole atTop (𝓝 ρ))
    (h : Smoothed B μ E σ δ T L)
    {τ : ℕ → Measure ℂ} [∀ n, IsFiniteMeasure (τ n)] [∀ n, NullSingletonClass (τ n)]
    {ν : Measure ℂ} [IsFiniteMeasure ν] [NullSingletonClass ν]
    {δ' T' : ℕ → ℝ} {L' E' : ℝ} (h' : Smoothed B ν E' τ δ' T' L')
    (hm : 0 < B.residualMass ρ) : μ = ν :=
  scale_cancel hm ((B.identify_remainder hρ h).1.trans (B.identify_remainder hρ h').1.symm)

/-- A persistent coefficient saturates the corresponding constraint.
Here the scalar upper bound is the one-index integrated dual inequality. -/
theorem saturation (i : ι) {t : ℝ} (ht : 0 ≤ t) (hi : 0 < β i)
    (hδ : Tendsto δ atTop (𝓝 0)) (hbound : ∀ n, a n i * t ≤ δ n) :
    t = 0 := by
  have hlim := le_of_tendsto_of_tendsto ((B.point i).mul_const t) hδ
    (Eventually.of_forall hbound)
  exact le_antisymm (nonpos_of_mul_nonpos_right hlim hi) ht

end Budget
#print axioms Budget.massAt_limit
#print axioms Budget.cutoff_limit
#print axioms Budget.weighted_diagonal_bound

#print axioms Budget.identify_remainder
#print axioms Budget.root_decomposition
#print axioms Budget.unique_target
#print axioms Budget.saturation
end RootSplit

