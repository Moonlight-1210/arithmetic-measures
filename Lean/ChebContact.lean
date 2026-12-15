import ChebLimit

/-!
The total slack of the integer tests in a normalized block cannot exceed
the gap between its certificate and the feasible objective. This also
bounds each individual contribution, even for a polynomial outside the block.
-/

noncomputable section
open MeasureTheory Real TraceRoots Polynomial TraceNormalize TraceBridge
  TraceMajorant ChebUnit ChebStability

namespace ChebContact
variable {B : Block} {μ : Measure ℝ} {H b : ℝ} {F : ℂ → ℂ}

theorem total (hm : mass B.s B.w = 1) (h : Feasible μ H) (hF : Differentiable ℂ F)
    (hu : ∀ x ∈ I, regular B.s x → B.value x ≤ field F x - b) :
    ∑ R ∈ B.s, B.w R * ((∫ x : ℝ, log ‖aeval (x:ℂ) R‖ ∂μ) + H * R.natDegree)
      ≤ objective F μ H - b := by
  have := h.2.1
  have hr : ∀ᵐ x : ℝ ∂μ, regular B.s x :=
    (ae_ball_iff B.s.countable_toSet).mpr fun R hR =>
      h.2.2.2 R (B.factor R hR).irred.ne_zero
  let g (R : P) (x : ℝ) := B.w R * log ‖aeval (x:ℂ) R‖
  have hi (R : P) (hR : R ∈ B.s) : Integrable (g R) μ :=
    (h.2.2.1 R (B.factor R hR).irred.ne_zero).1.const_mul (B.w R)
  have he : (∫ x, ∑ R ∈ B.s, g R x ∂μ) ≤ ∫ x, field F x - b ∂μ :=
    integral_mono_ae (integrable_finsetSum B.s hi) ((h.integrable hF).sub (integrable_const b))
      ((h.ae.and hr).mono fun x hx => hu x hx.1 hx.2)
  rw [integral_finsetSum B.s hi,integral_sub (h.integrable hF) (integrable_const b),
    integral_const,probReal_univ,one_smul] at he
  calc
    _ = (∑ R ∈ B.s, ∫ x, g R x ∂μ) + H * mass B.s B.w := by
      rw [mass,Finset.mul_sum,← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro R _
      rw [show g R = (fun x : ℝ => B.w R * log ‖aeval (x:ℂ) R‖) from rfl,
        integral_const_mul]
      ring
    _ ≤ _ := by rw [hm,objective]; linarith

theorem single (hm : mass B.s B.w = 1) (h : Feasible μ H) (hF : Differentiable ℂ F)
    (hu : ∀ x ∈ I, regular B.s x → B.value x ≤ field F x - b) (R : P) :
    B.w R * ((∫ x : ℝ, log ‖aeval (x:ℂ) R‖ ∂μ) + H * R.natDegree)
      ≤ objective F μ H - b := by
  have hn : ∀ p ∈ B.s, 0 ≤ B.w p * ((∫ x : ℝ, log ‖aeval (x:ℂ) p‖ ∂μ) +
      H * p.natDegree) := by
    intro p hp
    exact mul_nonneg (B.nonneg p) (by linarith [(h.2.2.1 p (B.factor p hp).irred.ne_zero).2])
  apply le_trans _ (total hm h hF hu)
  by_cases hR : R ∈ B.s
  · exact Finset.single_le_sum hn hR
  rw [B.outside R hR,zero_mul]
  exact Finset.sum_nonneg hn

#print axioms total
#print axioms single

end ChebContact
