import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.MeanValue

/-!
A uniform quadratic upper bound for the real part of an entire function
along the unit interval. The real-variable estimate uses two mean value
bounds and applies to all twice continuously differentiable functions.
-/

noncomputable section
open Set Metric
namespace ChebTaylor

theorem real_majorant {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ x ∈ Icc (0:ℝ) 1, ∃ d : ℝ, |d| ≤ A ∧
      ∀ y ∈ Icc (0:ℝ) 1, f y ≤ f x + d * (y-x) + A * (y-x)^2 := by
  have h₁ : ContDiff ℝ 1 (deriv f) := hf.deriv'
  have h₂ : ContDiff ℝ 0 (deriv (deriv f)) := h₁.deriv'
  have hK : IsCompact (Icc (0:ℝ) 1) := isCompact_Icc
  obtain ⟨B,hB⟩ := hK.exists_bound_of_continuousOn h₁.continuous.continuousOn
  obtain ⟨C,hC⟩ := hK.exists_bound_of_continuousOn h₂.continuous.continuousOn
  let A := max B C
  have ha : 0 ≤ A := (norm_nonneg _).trans
    ((hB _ (left_mem_Icc.mpr zero_le_one)).trans (le_max_left B C))
  refine ⟨A,ha,fun x hx => ⟨deriv f x,?_,fun y hy => ?_⟩⟩
  · rw [← Real.norm_eq_abs]
    exact (hB x hx).trans (le_max_left B C)
  let S := Icc (0:ℝ) 1 ∩ closedBall x ‖y-x‖
  have hS : Convex ℝ S := (convex_Icc _ _).inter (convex_closedBall _ _)
  have hxs : x ∈ S := ⟨hx,mem_closedBall_self (norm_nonneg _)⟩
  have hys : y ∈ S := ⟨hy,mem_closedBall.mpr (by rw [dist_eq_norm])⟩
  have hd : ∀ z ∈ S, ‖deriv f z - deriv f x‖ ≤ A * ‖y-x‖ := by
    intro z hz
    have hm := (convex_Icc (0:ℝ) 1).norm_image_sub_le_of_norm_deriv_le
      (fun t _ => hf.differentiable_deriv_two t)
      (fun t ht => (hC t ht).trans (le_max_right B C)) hx hz.1
    have hdist := mem_closedBall.mp hz.2
    rw [dist_eq_norm] at hdist
    exact hm.trans (mul_le_mul_of_nonneg_left hdist ha)
  have hdg : ∀ z ∈ S, HasDerivWithinAt (fun t => f t - deriv f x * t)
      (deriv f z - deriv f x) S z := by
    intro z _
    have hlin : HasDerivAt (fun t => deriv f x * t) (deriv f x) z := by
      simpa using (hasDerivAt_id' z).const_mul (deriv f x)
    exact ((hf.differentiable (by norm_num) z).hasDerivAt.sub hlin).hasDerivWithinAt
  have hm := hS.norm_image_sub_le_of_norm_hasDerivWithin_le hdg hd hxs hys
  rw [Real.norm_eq_abs,Real.norm_eq_abs,mul_assoc,← sq,sq_abs] at hm
  linarith [(le_abs_self _).trans hm]

theorem majorant {F : ℂ → ℂ} (hF : Differentiable ℂ F) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ x ∈ Icc (0:ℝ) 1, ∃ d : ℝ, |d| ≤ A ∧
      ∀ y ∈ Icc (0:ℝ) 1,
        (F (y:ℂ)).re ≤ (F (x:ℂ)).re + d * (y-x) + A * (y-x)^2 :=
  real_majorant hF.contDiff.real_of_complex

#print axioms real_majorant
#print axioms majorant
end ChebTaylor
