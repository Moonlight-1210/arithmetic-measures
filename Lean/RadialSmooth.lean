import RadialField
import ChebTaylor

/-! Linear radial modulus for twice continuously differentiable fields.
The disk coupling is centered at the contracted parameter. This preserves
the first-order cancellation and cancels the small radial denominator. -/
noncomputable section
open Real MeasureTheory Filter TraceCircleMeasure SweepInterval SweepMobius
open Set Metric
open scoped Classical
namespace RadialSmooth

lemma linearize {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ m ∈ ChebUnit.I, ∃ d : ℝ, |d| ≤ A ∧
    ∀ x ∈ ChebUnit.I, ∀ y ∈ ChebUnit.I,
      f y - f x ≤ d * (y-x) + A * (|y-m| + |y-x|) * |y-x| := by
  have h₁ : ContDiff ℝ 1 (deriv f) := hf.deriv'
  have h₂ : ContDiff ℝ 0 (deriv (deriv f)) := h₁.deriv'
  have hK : IsCompact ChebUnit.I := isCompact_Icc
  obtain ⟨B,hB⟩ := hK.exists_bound_of_continuousOn h₁.continuous.continuousOn
  obtain ⟨C,hC⟩ := hK.exists_bound_of_continuousOn h₂.continuous.continuousOn
  let A := max B C
  have ha : 0 ≤ A := (norm_nonneg _).trans
    ((hB _ (left_mem_Icc.mpr zero_le_one)).trans (le_max_left B C))
  refine ⟨A,ha,fun m hm => ⟨deriv f m,?_,fun x hx y hy => ?_⟩⟩
  · rw [← Real.norm_eq_abs]
    exact (hB m hm).trans (le_max_left B C)
  let S := ChebUnit.I ∩ closedBall y ‖y-x‖
  have hS : Convex ℝ S := (convex_Icc _ _).inter (convex_closedBall _ _)
  have hxs : x ∈ S := ⟨hx,mem_closedBall.mpr (by rw [dist_comm,dist_eq_norm])⟩
  have hys : y ∈ S := ⟨hy,mem_closedBall_self (norm_nonneg _)⟩
  have hd : ∀ z ∈ S, ‖deriv f z - deriv f m‖ ≤ A * (‖y-m‖ + ‖y-x‖) := by
    intro z hz
    have hh := (convex_Icc (0:ℝ) 1).norm_image_sub_le_of_norm_deriv_le
      (fun t _ => hf.differentiable_deriv_two t)
      (fun t ht => (hC t ht).trans (le_max_right B C)) hm hz.1
    have hdist := mem_closedBall.mp hz.2
    rw [dist_eq_norm] at hdist
    exact hh.trans (mul_le_mul_of_nonneg_left
      ((norm_sub_le_norm_sub_add_norm_sub z y m).trans (by linarith)) ha)
  have hdg : ∀ z ∈ S, HasDerivWithinAt (fun t => f t - deriv f m * t)
      (deriv f z - deriv f m) S z := by
    intro z _
    have hlin : HasDerivAt (fun t => deriv f m * t) (deriv f m) z := by
      simpa using (hasDerivAt_id' z).const_mul (deriv f m)
    exact ((hf.differentiable (by norm_num) z).hasDerivAt.sub hlin).hasDerivWithinAt
  have hv := hS.norm_image_sub_le_of_norm_hasDerivWithin_le hdg hd hxs hys
  simp only [Real.norm_eq_abs] at hv
  linarith [(le_abs_self _).trans hv]

lemma estimate {a : ℂ} {r : ℝ} (ha : ‖a‖ ≤ 1) (hr : 0 < r) (hr1 : r < 1) :
    let b := (r:ℂ)*a
    let D := 1-‖b‖^2
    ∀ᵐ ζ ∂ω 0 1, |point b ζ - point a ζ| ≤ (1-r)/D * ‖φ b ζ-b‖ ∧
      |point b ζ - point a ζ| ≤ ‖φ b ζ-b‖ := by
  let b := (r:ℂ)*a
  let D := 1-‖b‖^2
  have he : 1-r ≤ D := by
    unfold D
    nlinarith [RadialField.radial_norm hr ha, show ‖b‖ ≤ r from RadialField.radial_norm hr ha,
      norm_nonneg b]
  have hd := (sub_pos.mpr hr1).trans_le he
  filter_upwards [ae_unit a,ae_unit b,ae_point a,ae_point b,RadialField.coupling hr hr1 ha]
    with ζ ha' hb' hx hy hh
  have ht := RadialField.chord ha' hb'
  rw [← hy.2,← hx.2,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] at ht
  have hu : |point b ζ - point a ζ| ≤ (1-r)/D * ‖φ b ζ-b‖ := by
    change D * ‖φ b ζ - φ a ζ‖ ≤ 2*(1-r) * ‖φ b ζ-b‖ at hh
    rw [div_mul_eq_mul_div,le_div_iff₀ hd]
    linarith [mul_le_mul_of_nonneg_left ht hd.le]
  exact ⟨hu,hu.trans (mul_le_of_le_one_left (norm_nonneg _) ((div_le_one hd).mpr he))⟩

#print axioms linearize
#print axioms estimate
end RadialSmooth
