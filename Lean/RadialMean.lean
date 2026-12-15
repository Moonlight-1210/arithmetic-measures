import RadialField

/-! Barycenters of the swept real probabilities and their radial change. -/
noncomputable section
open MeasureTheory Filter Real TraceCircleMeasure SweepMobius SweepInterval ChebBernstein
open scoped Classical ComplexConjugate
namespace RadialMean

def center (b : ℂ) := (1+b.re)/2

lemma mem {b : ℂ} (hb : ‖b‖ ≤ 1) : center b ∈ ChebUnit.I := by
  obtain ⟨hl,hu⟩ := abs_le.mp ((Complex.abs_re_le_norm b).trans hb)
  unfold center
  exact ⟨by linarith,by linarith⟩

lemma integrable (b : ℂ) : Integrable (point b) (ω 0 1) := by
  apply (integrable_const (1:ℝ)).mono' (point_measurable b).aestronglyMeasurable
  filter_upwards [ae_point b] with ζ hζ
  rw [Real.norm_eq_abs,abs_of_nonneg hζ.1.1]
  exact hζ.1.2

lemma point_eq (b : ℂ) : ∀ᵐ ζ ∂ω 0 1, point b ζ = center (φ b ζ) := by
  filter_upwards [ae_unit b] with ζ hζ
  have hn : φ b ζ ≠ 0 := norm_ne_zero_iff.mp (by rw [hζ]; norm_num)
  have he : J (φ b ζ) = (center (φ b ζ):ℂ) := by
    calc
      J (φ b ζ) = (2 + (φ b ζ + (φ b ζ)⁻¹))/4 := by unfold J; field_simp; ring
      _ = _ := by
        rw [Complex.inv_eq_conj hζ,Complex.add_conj]
        unfold center
        push_cast
        ring
  rw [point,he,Complex.ofReal_re]

lemma re_mean {b : ℂ} (hb : ‖b‖ ≤ 1) : (∫ ζ, (φ b ζ).re ∂ω 0 1) = b.re := by
  rcases hb.eq_or_lt with h|h
  · have he : (fun ζ => (φ b ζ).re) =ᵐ[ω 0 1] fun _ => b.re :=
      (ae_boundary h).mono fun _ hζ => congrArg Complex.re hζ
    rw [integral_congr_ae he,integral_const,probReal_univ,one_smul]
  have hg := SweepMoment.regular h
  have hi : CircleIntegrable (φ b) 0 1 :=
    (hg.continuousOn.mono Metric.sphere_subset_closedBall).circleIntegrable'
  rw [avg_circle _ _ (by unfold φ; fun_prop)]
  change circleAverage (Complex.reCLM ∘ φ b) 0 1 = _
  rw [Complex.reCLM.circleAverage_comp_comm hi,
    (hg.diffContOnCl_ball (Set.Subset.refl _)).circleAverage]
  change (φ b 0).re = _
  rw [φ,add_zero,mul_zero,zero_add,div_one]

lemma mean {b : ℂ} (hb : ‖b‖ ≤ 1) : (∫ ζ, point b ζ ∂ω 0 1) = center b := by
  have hi : Integrable (fun ζ => (φ b ζ).re) (ω 0 1) := by
    apply (integrable_const (1:ℝ)).mono' (by apply Measurable.aestronglyMeasurable; unfold φ; fun_prop)
    filter_upwards [ae_unit b] with ζ hζ
    rw [Real.norm_eq_abs]
    exact (Complex.abs_re_le_norm _).trans hζ.le
  rw [integral_congr_ae (point_eq b)]
  unfold center
  rw [integral_div,integral_add (integrable_const _) hi,integral_const,probReal_univ,
    one_smul,re_mean hb]

lemma half (a b : ℂ) : |center a - center b| ≤ ‖a-b‖/2 := by
  rw [show center a - center b = (a-b).re/2 by rw [Complex.sub_re]; unfold center; ring,
    abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  exact div_le_div_of_nonneg_right (Complex.abs_re_le_norm _) (by norm_num)

lemma chord (b : ℂ) : ∀ᵐ ζ ∂ω 0 1, |point b ζ - center b| ≤ ‖φ b ζ-b‖ := by
  filter_upwards [point_eq b] with ζ hζ
  rw [hζ]
  exact (half _ _).trans (half_le_self (norm_nonneg _))

lemma move {a : ℂ} {r : ℝ} (ha : ‖a‖ ≤ 1) (hr1 : r < 1) :
    |center ((r:ℂ)*a) - center a| ≤ 1-r := by
  apply (half _ _).trans
  rw [norm_sub_rev,← one_sub_mul,← Complex.ofReal_one,← Complex.ofReal_sub,
    norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (sub_pos.mpr hr1)]
  exact (half_le_self (by positivity)).trans
    (mul_le_of_le_one_right (sub_nonneg.mpr hr1.le) ha)

#print axioms RadialMean.mem
#print axioms RadialMean.integrable
#print axioms RadialMean.mean
#print axioms RadialMean.chord
#print axioms RadialMean.move
end RadialMean

