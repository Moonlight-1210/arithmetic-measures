import HatSeries
import HatTest

/-!
The energy distance controls interval Lipschitz tests and in particular
any fixed entire external field restricted to the real unit interval.
-/
noncomputable section
open Real MeasureTheory ChebUnit TraceEmbedding ChebStability
namespace HatField

variable {μ ν : Measure ℝ} {H J : ℝ} {f : ℝ → ℝ}

theorem unit (hμ : Feasible μ H) (hν : Feasible ν J) (hf : LipschitzOnWith 1 f I) :
    2 * ((∫ x, f x ∂μ) - ∫ x, f x ∂ν)^2 ≤ LogKernel.gap (emb μ) (emb ν) := by
  have := hμ.2.1
  have := hν.2.1
  obtain ⟨g,hg,he⟩ := hf.extend_real
  have em : f =ᵐ[μ] g := hμ.ae.mono fun _ hx => he hx
  have en : f =ᵐ[ν] g := hν.ae.mono fun _ hx => he hx
  rw [integral_congr_ae em,integral_congr_ae en]
  exact (mul_le_mul_of_nonneg_left (HatTest.bound hμ.ae hν.ae hg)
    (by norm_num : (0:ℝ) ≤ 2)).trans (HatSeries.cdf hμ hν)

theorem lipschitz (hμ : Feasible μ H) (hν : Feasible ν J) {L : ℝ} (hL : 0 < L)
    (hf : ∀ x ∈ I, ∀ y ∈ I, ‖f x - f y‖ ≤ L * ‖x-y‖) :
    |(∫ x, f x ∂μ) - ∫ x, f x ∂ν| ≤ L * sqrt (LogKernel.gap (emb μ) (emb ν)) := by
  have hu : LipschitzOnWith 1 (fun x => f x / L) I := by
    apply LipschitzOnWith.mk_one
    intro x hx y hy
    rw [dist_eq_norm,dist_eq_norm,← sub_div,norm_div,Real.norm_eq_abs L,abs_of_pos hL,
      div_le_iff₀ hL,mul_comm]
    exact hf x hx y hy
  have ht := unit hμ hν hu
  rw [integral_div,integral_div,← sub_div] at ht
  rw [mul_comm,← div_le_iff₀ hL,← abs_of_pos hL,← abs_div]
  apply Real.le_sqrt_of_sq_le
  rw [sq_abs]
  linarith [sq_nonneg (((∫ x, f x ∂μ) - ∫ x, f x ∂ν)/L)]

theorem bound {F : ℂ → ℂ} (hF : Differentiable ℂ F) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ (μ ν : Measure ℝ) (H J : ℝ), Feasible μ H → Feasible ν J →
      |(∫ x, field F x ∂μ) - ∫ x, field F x ∂ν| ≤
        L * sqrt (LogKernel.gap (emb μ) (emb ν)) := by
  have hf : ContDiff ℝ 1 (field F) := hF.contDiff.real_of_complex
  have hd : ContDiff ℝ 0 (deriv (field F)) := hf.deriv'
  obtain ⟨C,hC⟩ := (isCompact_Icc (a:=(0:ℝ)) (b:=1)).exists_bound_of_continuousOn
    hd.continuous.continuousOn
  have hL : 0 < max C 1 := zero_lt_one.trans_le (le_max_right _ _)
  refine ⟨_,hL.le,?_⟩
  intro μ ν H J hμ hν
  apply lipschitz hμ hν hL
  intro x hx y hy
  exact (convex_Icc (0:ℝ) 1).norm_image_sub_le_of_norm_deriv_le
    (fun t _ => hf.differentiable (by norm_num) t)
    (fun t ht => (hC t ht).trans (le_max_left _ _)) hy hx

#print axioms HatField.unit
#print axioms HatField.lipschitz
#print axioms HatField.bound
end HatField

