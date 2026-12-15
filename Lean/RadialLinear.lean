import RadialMean
import RadialSmooth
import RadialRefund

/-! Integrating the centered Taylor bound gives a linear error.
It remains uniform as the inverse parameter reaches the circle. -/
noncomputable section
open Real MeasureTheory Filter TraceCircleMeasure SweepInterval SweepMobius
open SweepBase TraceRoots TraceNormalize ChebUnit ChebStability RadialMean
open scoped Classical
namespace RadialLinear

theorem smooth {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (a : ℂ), ‖a‖ ≤ 1 → ∀ r : ℝ, 0 < r → r < 1 →
    (∫ x, f x ∂β ((r:ℂ)*a)) - (∫ x, f x ∂β a) ≤ C*(1-r) := by
  obtain ⟨A,hA,h⟩ := RadialSmooth.linearize hf
  refine ⟨3*A,by positivity,?_⟩
  intro a ha r hr hr1
  let b := (r:ℂ)*a
  let D := 1-‖b‖^2
  have hb : ‖b‖ ≤ r := RadialField.radial_norm hr ha
  have hu := hb.trans hr1.le
  have hp : 0 < D := by unfold D; nlinarith [norm_nonneg b]
  have hε : 0 < 1-r := sub_pos.mpr hr1
  obtain ⟨d,hd,hl⟩ := h (center b) (mem hu)
  let K := 2*A*((1-r)/D)
  have hi (c : ℂ) : Integrable (fun ζ => f (point c ζ)) (ω 0 1) := by
    have ht := SweepMix.cont_int (SweepInterval.support c) hf.continuous
    rw [β,integrable_map_measure hf.continuous.aestronglyMeasurable
      (point_measurable c).aemeasurable] at ht
    exact ht
  have he (c : ℂ) : (∫ x, f x ∂β c) = ∫ ζ, f (point c ζ) ∂ω 0 1 :=
    integral_map (point_measurable c).aemeasurable hf.continuous.aestronglyMeasurable
  have hm : (∫ ζ, f (point b ζ) - f (point a ζ) ∂ω 0 1) ≤
      ∫ ζ, d * (point b ζ - point a ζ) + K * ‖φ b ζ-b‖^2 ∂ω 0 1 := by
    apply integral_mono_ae ((hi b).sub (hi a))
      ((((integrable b).sub (integrable a)).const_mul d).add
        ((SweepMoment.variance_int b).const_mul K))
    filter_upwards [ae_point a,ae_point b,chord b,RadialSmooth.estimate ha hr hr1]
      with ζ hx hy ht hz
    apply (hl _ hx.1 _ hy.1).trans
    apply add_le_add le_rfl
    have hw : |point b ζ - center b| + |point b ζ - point a ζ| ≤
        ‖φ b ζ-b‖ + ‖φ b ζ-b‖ := add_le_add ht hz.2
    refine (mul_le_mul (mul_le_mul_of_nonneg_left hw hA) hz.1 (abs_nonneg _)
      (by positivity)).trans_eq ?_
    change A * (‖φ b ζ-b‖ + ‖φ b ζ-b‖) * ((1-r)/D * ‖φ b ζ-b‖) = K * ‖φ b ζ-b‖^2
    unfold K
    ring
  rw [integral_add (f:=fun ζ => d*(point b ζ - point a ζ))
    (by exact ((integrable b).sub (integrable a)).const_mul d)
    ((SweepMoment.variance_int b).const_mul K),integral_const_mul,integral_const_mul,
    integral_sub (integrable b) (integrable a),mean hu,mean ha,SweepMoment.variance hu] at hm
  have hd' : d * (center b - center a) ≤ A * (1-r) :=
    (le_abs_self _).trans (by
      rw [abs_mul]
      exact mul_le_mul hd (move ha hr1) (abs_nonneg _) hA)
  have heq : K * (1-‖b‖^2) = 2*A*(1-r) := by
    change 2*A*((1-r)/D)*D = _
    rw [mul_assoc,div_mul_cancel₀ _ hp.ne']
  rw [he,he,← integral_sub (hi b) (hi a)]
  exact hm.trans (by linarith)

theorem bound {F : ℂ → ℂ} (hF : Differentiable ℂ F) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (R : P), Factor R → ∀ r : ℝ, 0 < r → r < 1 →
      value F ≤ SweepLimit.score F R + RadialRefund.cost r R + C * (1-r) := by
  obtain ⟨C,hC,h⟩ := smooth (f:=field F) hF.contDiff.real_of_complex
  refine ⟨C,hC,?_⟩
  intro R hR r hr hr1
  refine (ChebUnit.lower hF (RadialRefund.feasible hR hr hr1)).trans ?_
  have hi (z : ℂ) (_ : z ∈ rootsOf R) :=
    SweepMix.cont_int (RadialBase.support r z) (continuous_field hF)
  have hj (z : ℂ) (_ : z ∈ rootsOf R) :=
    SweepMix.cont_int (SweepDisk.support z) (continuous_field hF)
  have hs (z : ℂ) (_ : z ∈ rootsOf R) :
      (∫ x, field F x ∂RadialBase.ν r z) - (∫ x, field F x ∂SweepDisk.β z) ≤ C*(1-r) :=
    h (u z) (u_le z) r hr hr1
  have hh := Finset.sum_le_sum hs
  rw [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,count_roots hR.simple] at hh
  rw [SweepLimit.score,objective,objective,RadialObjective.row,SweepMix.integral hR hi,
    SweepMix.integral hR hj]
  have hd := ChebOrbit.pos hR
  field_simp
  linarith

#print axioms smooth
#print axioms bound
end RadialLinear
