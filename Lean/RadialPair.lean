import RadialExact
import SweepMetric
import SweepDouble

/-!
The regularized pair energy is computed even on the diagonal.
Its logarithmic kernel is integrable before the truncation step.
-/
noncomputable section
open MeasureTheory Filter Real SweepBase ChebBernstein
open scoped Classical ComplexConjugate
namespace RadialBase

variable {r : ℝ}

lemma null_singleton (hr : 0 < r) (hr1 : r < 1) (w : ℂ) : NullSingletonClass (ν r w) := by
  constructor
  intro x
  have h : ∀ᵐ y : ℝ ∂ν r w, y ≠ x :=
    (RadialBase.exact hr hr1 w (x:ℂ)).1.mono fun _ hy e => hy (congrArg Complex.ofReal e)
  simpa [ae_iff] using h

lemma ae_distinct (hr : 0 < r) (hr1 : r < 1) (z w : ℂ) :
    ∀ᵐ p : ℝ×ℝ ∂(ν r z).prod (ν r w), p.1 ≠ p.2 := by
  let _ := null_singleton hr hr1 w
  rw [ae_iff]
  simp only [not_not]
  rw [Measure.prod_apply (measurableSet_eq_fun measurable_fst measurable_snd)]
  have hz (x : ℝ) : Prod.mk x ⁻¹' {p : ℝ × ℝ | p.1 = p.2} = {x} := by ext y; simp [eq_comm]
  simp [hz]

private lemma norm_diff (x y : ℝ) : ‖(y:ℂ)-(x:ℂ)‖ = |x-y| := by
  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]

lemma inner {a : ℂ} (ha0 : a ≠ 0) (ha : ‖a‖ < 1) {x : ℝ} (hx : x ∈ ChebUnit.I) :
    (∫ y : ℝ, log |x-y| ∂SweepInterval.β a) = log ‖(x:ℂ)-J a‖ + log ‖a‖ := by
  have hp := SweepMetric.norm_u hx
  have h₁ : u (x:ℂ) - a ≠ 0 := by
    apply sub_ne_zero.mpr
    intro e
    rw [e] at hp
    exact ha.ne hp
  have h₂ : 1-u (x:ℂ)*a ≠ 0 := by rw [mul_comm]; exact one_sub_ne ha hp.le
  have he := (SweepInterval.log_identity hp ha0 h₁ h₂).2
  rw [J_u, reflect hp, mul_comm (u (x:ℂ)) a,
    log_mul (by norm_num) (norm_ne_zero_iff.mpr ha0)] at he
  have hj := (disk_exact ha (u_ne (x:ℂ)) hp.le).2.2
  rw [J_u, hp, mul_one] at hj
  simp_rw [norm_diff x] at hj
  linarith

theorem pair_exact (hr : 0 < r) (hr1 : r < 1) (z w : ℂ) :
    Integrable (fun p : ℝ×ℝ => log |p.1-p.2|) ((ν r z).prod (ν r w)) ∧
    (∫ p : ℝ×ℝ, log |p.1-p.2| ∂(ν r z).prod (ν r w)) = B (r^2) z w := by
  let v := (r:ℂ)*u w
  have hv : v ≠ 0 := radial_ne hr w
  have hv1 : ‖v‖ < 1 := radial_lt hr hr1 w
  have hc := disk_exact (radial_lt hr hr1 z) hv hv1.le
  have hj : Integrable (fun x : ℝ => log ‖(x:ℂ)-J v‖ + log ‖v‖) (ν r z) :=
    hc.2.1.add (integrable_const _)
  have he : (fun x : ℝ => ∫ y : ℝ, log |x-y| ∂ν r w) =ᵐ[ν r z]
      (fun x => log ‖(x:ℂ)-J v‖ + log ‖v‖) :=
    (ae_interval r z).mono fun _ hx => inner hv hv1 hx
  have hh := hj.congr he.symm
  have hint : Integrable (fun p : ℝ×ℝ => log |p.1-p.2|) ((ν r z).prod (ν r w)) := by
    have hm : Measurable (fun p : ℝ×ℝ => log |p.1-p.2|) := by fun_prop
    apply (integrable_prod_iff hm.aestronglyMeasurable).mpr
    refine ⟨Eventually.of_forall fun x => ?_, hh.neg.congr ?_⟩
    · have ht := (RadialBase.exact hr hr1 w (x:ℂ)).2.1
      simp_rw [norm_diff x] at ht
      exact ht
    filter_upwards [ae_interval r z] with x hx
    simp only [Pi.neg_apply, ← integral_neg]
    apply integral_congr_ae
    filter_upwards [ae_interval r w] with y hy
    have hle : |x-y| ≤ 1 := abs_le.mpr ⟨by linarith [hx.1,hy.2],by linarith [hx.2,hy.1]⟩
    rw [Real.norm_eq_abs, abs_of_nonpos (Real.log_nonpos (abs_nonneg _) hle)]
  refine ⟨hint, ?_⟩
  have hi : Integrable (fun x : ℝ => log ‖(x:ℂ)-J v‖) (ν r z) := hc.2.1
  rw [integral_prod _ hint, integral_congr_ae he, integral_add hi (integrable_const _),
    integral_const, probReal_univ, one_smul]
  unfold ν
  rw [hc.2.2, log_mul (by norm_num) (norm_ne_zero_iff.mpr hv),
    map_mul (starRingEnd ℂ), Complex.conj_ofReal]
  unfold B v
  push_cast
  rw [show (r:ℂ) * conj (u z) * ((r:ℂ) * u w) = (r:ℂ)^2 * conj (u z) * u w by ring,
    show (r:ℂ) * u z * ((r:ℂ) * u w) = (r:ℂ)^2 * u z * u w by ring]
  ring

theorem pair (hr : 0 < r) (hr1 : r < 1) (z w : ℂ) (N : ℕ) :
    B (r^2) z w ≤ ∫ p, SweepDouble.clip N p ∂(ν r z).prod (ν r w) := by
  obtain ⟨hi,he⟩ := pair_exact hr hr1 z w
  rw [← he]
  apply integral_mono_ae hi (SweepMix.prod_int (support r z) (support r w)
    (SweepDouble.continuous_clip N))
  filter_upwards [ae_distinct hr hr1 z w] with p hp
  exact log_le_log (abs_pos.mpr (sub_ne_zero.mpr hp)) (le_max_right _ _)

#print axioms RadialBase.pair_exact
#print axioms RadialBase.pair
end RadialBase

