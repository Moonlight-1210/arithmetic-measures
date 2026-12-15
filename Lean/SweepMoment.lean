import SweepInterval

/-! Exact second moment of the transported circle about its parameter. -/
noncomputable section
open MeasureTheory Filter Real TraceCircleMeasure Metric SweepMobius
open scoped Classical ComplexConjugate
namespace SweepMoment

variable {u : ℂ}

lemma regular (hu : ‖u‖ < 1) :
    DifferentiableOn ℂ (φ u) (closedBall 0 |(1:ℝ)|) := by
  have hh (ζ : ℂ) (hζ : ζ ∈ closedBall (0:ℂ) |(1:ℝ)|) : conj u * ζ + 1 ≠ 0 := by
    have hζ' : ‖ζ‖ ≤ 1 := by simpa [mem_closedBall, dist_zero_right] using hζ
    have hl : ‖conj u * ζ‖ < 1 := by
      rw [norm_mul, Complex.norm_conj]
      exact (mul_le_of_le_one_right (norm_nonneg _) hζ').trans_lt hu
    intro h
    rw [add_eq_zero_iff_eq_neg.mp h, norm_neg, norm_one] at hl
    exact lt_irrefl _ hl
  exact DifferentiableOn.div (c:=fun ζ : ℂ => u + ζ)
    (d:=fun ζ => conj u * ζ + 1) (by fun_prop) (by fun_prop) hh

lemma moment (hu : ‖u‖ ≤ 1) :
    (∫ ζ, (φ u ζ * conj u).re ∂ω 0 1) = ‖u‖^2 := by
  rcases hu.eq_or_lt with h | h
  · have he : (fun ζ => (φ u ζ * conj u).re) =ᵐ[ω 0 1] fun _ => ‖u‖^2 := by
      filter_upwards [ae_boundary h] with ζ hζ
      rw [hζ, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    rw [integral_congr_ae he, integral_const, probReal_univ, one_smul]
  let g (ζ : ℂ) := φ u ζ * conj u
  have hg : DifferentiableOn ℂ g (closedBall 0 |(1:ℝ)|) :=
    (regular h).mul (differentiableOn_const _)
  have hi : CircleIntegrable g 0 1 :=
    (hg.continuousOn.mono sphere_subset_closedBall).circleIntegrable'
  rw [avg_circle _ _ (by unfold φ; fun_prop)]
  change circleAverage (Complex.reCLM ∘ g) 0 1 = _
  rw [Complex.reCLM.circleAverage_comp_comm hi,
    (hg.diffContOnCl_ball (Set.Subset.refl _)).circleAverage]
  change (φ u 0 * conj u).re = _
  rw [φ, add_zero, mul_zero, zero_add, div_one, Complex.mul_conj,
    Complex.ofReal_re, Complex.normSq_eq_norm_sq]

lemma variance_int (u : ℂ) : Integrable (fun ζ => ‖φ u ζ - u‖^2) (ω 0 1) := by
  apply (integrable_const ((1 + ‖u‖)^2 : ℝ)).mono'
    (by apply Measurable.aestronglyMeasurable; unfold φ; fun_prop)
  filter_upwards [ae_unit u] with ζ hζ
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans (by rw [hζ])) _

theorem variance (hu : ‖u‖ ≤ 1) :
    (∫ ζ, ‖φ u ζ - u‖^2 ∂ω 0 1) = 1 - ‖u‖^2 := by
  have he : (fun ζ => ‖φ u ζ - u‖^2) =ᵐ[ω 0 1]
      (fun ζ => (1 + ‖u‖^2) - 2 * (φ u ζ * conj u).re) := by
    filter_upwards [ae_unit u] with ζ hζ
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_sub, Complex.normSq_eq_norm_sq,
      Complex.normSq_eq_norm_sq, hζ, one_pow]
  have hi : Integrable (fun ζ => (φ u ζ * conj u).re) (ω 0 1) := by
    apply (integrable_const ‖u‖).mono' (by unfold φ; fun_prop)
    filter_upwards [ae_unit u] with ζ hζ
    rw [Real.norm_eq_abs]
    exact (Complex.abs_re_le_norm _).trans (by rw [norm_mul, Complex.norm_conj, hζ, one_mul])
  rw [integral_congr_ae he, integral_sub (integrable_const _) (hi.const_mul 2),
    integral_const, probReal_univ, one_smul, integral_const_mul, moment hu]
  ring

#print axioms SweepMoment.moment
#print axioms SweepMoment.variance_int
#print axioms SweepMoment.variance
end SweepMoment

