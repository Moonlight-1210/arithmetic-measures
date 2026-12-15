import RadialBase
import SweepMoment

/-!
Coupling the two radial sweeps with the same circle variable gives
a uniform mean square bound, including boundary parameters. The
application to external fields needs only a Lipschitz bound on [0,1].
-/
noncomputable section
open Real Filter MeasureTheory TraceCircleMeasure ChebBernstein SweepBase
open SweepMobius SweepInterval
open scoped ComplexConjugate Classical
namespace RadialField

variable {a b ζ : ℂ} {r : ℝ}

lemma radial_norm (hr : 0 < r) (ha : ‖a‖ ≤ 1) : ‖(r:ℂ)*a‖ ≤ r := by
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr]
  exact mul_le_of_le_one_right hr.le ha

lemma affine (hd : conj a*ζ + 1 ≠ 0) : φ a ζ * (conj a*ζ + 1) = a+ζ :=
  div_mul_cancel₀ _ hd

lemma offset (hb : ‖b‖ ≤ 1) (hζ : ‖ζ‖ = 1) (hd : conj b*ζ + 1 ≠ 0) :
    ‖φ b ζ - b‖ * ‖conj b*ζ + 1‖ = 1-‖b‖^2 := by
  have he : (φ b ζ - b)*(conj b*ζ + 1) = (1-b*conj b)*ζ := by
    rw [sub_mul,affine hd]
    ring
  have hc : (1:ℂ)-b*conj b = ((1-‖b‖^2:ℝ):ℂ) := by
    rw [Complex.mul_conj']
    push_cast
    rfl
  rw [← norm_mul,he,norm_mul,hζ,mul_one,hc,Complex.norm_real,Real.norm_eq_abs]
  exact abs_of_nonneg (sub_nonneg.mpr (pow_le_one₀ (norm_nonneg _) hb))

lemma coupling (hr : 0 < r) (hr1 : r < 1) (ha : ‖a‖ ≤ 1) :
    ∀ᵐ ζ ∂ω 0 1,
      (1-‖(r:ℂ)*a‖^2) * ‖φ ((r:ℂ)*a) ζ - φ a ζ‖ ≤
        2*(1-r) * ‖φ ((r:ℂ)*a) ζ - (r:ℂ)*a‖ := by
  let b := (r:ℂ)*a
  have hb : ‖b‖ ≤ 1 := (radial_norm hr ha).trans hr1.le
  filter_upwards [TraceArcsineFour.on_sphere,ae_unit a,
    affine_ne (conj a) 1 one_ne_zero,affine_ne (conj b) 1 one_ne_zero] with ζ hz hua hda hdb
  have hζ : ‖ζ‖ = 1 := by simpa [mem_sphere_iff_norm] using hz
  have he : (φ b ζ - φ a ζ)*(conj b*ζ + 1) =
      ((1-r:ℝ):ℂ)*(φ a ζ * conj a * ζ - a) := by
    rw [sub_mul,affine hdb]
    unfold b
    rw [map_mul,Complex.conj_ofReal,Complex.ofReal_sub,Complex.ofReal_one]
    linear_combination -(affine hda)
  have he' : ‖φ b ζ - φ a ζ‖ * ‖conj b*ζ + 1‖ ≤ 2*(1-r) := by
    rw [← norm_mul,he,norm_mul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos (sub_pos.mpr hr1),mul_comm (2:ℝ)]
    apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr hr1.le)
    apply (norm_sub_le _ _).trans
    rw [norm_mul,norm_mul,hua,hζ,Complex.norm_conj]
    linarith
  change (1-‖b‖^2)*‖φ b ζ - φ a ζ‖ ≤ 2*(1-r)*‖φ b ζ-b‖
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr hdb)
  rw [mul_assoc,mul_assoc (2*(1-r)), offset hb hζ hdb,mul_comm (2*(1-r))]
  exact mul_le_mul_of_nonneg_left he' (sub_nonneg.mpr (pow_le_one₀ (norm_nonneg _) hb))

lemma int_distance (a b : ℂ) (n : ℕ) :
    Integrable (fun ζ => ‖φ b ζ - φ a ζ‖^n) (ω 0 1) := by
  apply (integrable_const ((2:ℝ)^n)).mono' (by unfold φ; fun_prop)
  filter_upwards [ae_unit a,ae_unit b] with ζ ha hb
  rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans (by rw [ha,hb]; norm_num)) _

theorem square (hr : 0 < r) (hr1 : r < 1) (ha : ‖a‖ ≤ 1) :
    (∫ ζ, ‖φ ((r:ℂ)*a) ζ - φ a ζ‖^2 ∂ω 0 1) ≤ 4*(1-r) := by
  let b := (r:ℂ)*a
  have hb : ‖b‖ ≤ r := radial_norm hr ha
  let D := 1-‖b‖^2
  have hl : 1-r ≤ D := by
    unfold D
    nlinarith [norm_nonneg b]
  have hp := (sub_pos.mpr hr1).trans_le hl
  have hi := int_distance a b 2
  have hj := SweepMoment.variance_int b
  have hh : ∀ᵐ ζ ∂ω 0 1, D^2 * ‖φ b ζ - φ a ζ‖^2 ≤
      (2*(1-r))^2 * ‖φ b ζ - b‖^2 := by
    filter_upwards [coupling hr hr1 ha] with ζ hζ
    rw [← mul_pow,← mul_pow]
    exact pow_le_pow_left₀ (by positivity) hζ 2
  have he := integral_mono_ae (hi.const_mul _) (hj.const_mul _) hh
  rw [integral_const_mul,integral_const_mul,SweepMoment.variance (hb.trans hr1.le)] at he
  change D^2 * (∫ ζ, ‖φ b ζ - φ a ζ‖^2 ∂ω 0 1) ≤ (2*(1-r))^2*D at he
  apply le_of_mul_le_mul_left _ (pow_pos hp 2)
  change D^2 * (∫ ζ, ‖φ b ζ - φ a ζ‖^2 ∂ω 0 1) ≤ D^2*(4*(1-r))
  have hpos : 0 ≤ 4*(1-r)*D := by have := sub_pos.mpr hr1; positivity
  exact he.trans (by linarith [mul_le_mul_of_nonneg_left hl hpos])

theorem mean (hr : 0 < r) (hr1 : r < 1) (ha : ‖a‖ ≤ 1) :
    (∫ ζ, ‖φ ((r:ℂ)*a) ζ - φ a ζ‖ ∂ω 0 1) ≤ 2*sqrt (1-r) := by
  let b := (r:ℂ)*a
  let s := sqrt (1-r)
  have hs : 0 < s := sqrt_pos.mpr (sub_pos.mpr hr1)
  have he : s^2 = 1-r := sq_sqrt (sub_nonneg.mpr hr1.le)
  have hi : Integrable (fun ζ => ‖φ b ζ - φ a ζ‖) (ω 0 1) := by
    simpa only [pow_one] using int_distance a b 1
  have hm : (∫ ζ, 4*s*‖φ b ζ - φ a ζ‖ ∂ω 0 1) ≤
      ∫ ζ, ‖φ b ζ - φ a ζ‖^2 + 4*(1-r) ∂ω 0 1 := by
    apply integral_mono (hi.const_mul _) ((int_distance a b 2).add (integrable_const _))
    intro ζ
    simp only [Pi.add_apply]
    nlinarith [sq_nonneg (‖φ b ζ - φ a ζ‖ - 2*s)]
  rw [integral_const_mul,integral_add (int_distance a b 2) (integrable_const _),
    integral_const,probReal_univ,one_smul] at hm
  apply le_of_mul_le_mul_left _ (show 0 < 4*s by positivity)
  have hh : (∫ ζ, ‖φ b ζ - φ a ζ‖^2 ∂ω 0 1) ≤ 4*(1-r) := square hr hr1 ha
  change 4*s * (∫ ζ, ‖φ b ζ - φ a ζ‖ ∂ω 0 1) ≤ 4*s*(2*s)
  linarith


lemma chord (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) :
    ‖J b - J a‖ ≤ ‖b - a‖/2 := by
  have ha' : a ≠ 0 := norm_ne_zero_iff.mp (by rw [ha]; norm_num)
  have hb' : b ≠ 0 := norm_ne_zero_iff.mp (by rw [hb]; norm_num)
  have hc : ‖b*a - 1‖ ≤ 2 := by
    apply (norm_sub_le _ _).trans
    rw [norm_mul,ha,hb,norm_one]
    norm_num
  rw [J_diff hb' ha',norm_div,norm_mul,norm_mul,norm_mul,Complex.norm_ofNat,hb,ha]
  linarith [mul_le_mul_of_nonneg_left hc (norm_nonneg (b-a))]

theorem lipschitz {g : ℝ → ℝ} (hg : Continuous g) {L : ℝ} (hL : 0 ≤ L)
    (hl : ∀ x ∈ ChebUnit.I, ∀ y ∈ ChebUnit.I, ‖g y - g x‖ ≤ L * ‖y - x‖)
    (hr : 0 < r) (hr1 : r < 1) (ha : ‖a‖ ≤ 1) :
    |(∫ x, g x ∂β ((r:ℂ)*a)) - (∫ x, g x ∂β a)| ≤ L * sqrt (1-r) := by
  let b := (r:ℂ)*a
  have hi (c : ℂ) : Integrable (fun ζ => g (point c ζ)) (ω 0 1) := by
    have ht : IntegrableOn g ChebUnit.I (β c) :=
      hg.continuousOn.integrableOn_compact isCompact_Icc
    rw [IntegrableOn,Measure.restrict_eq_self_of_ae_mem (ae_interval c),β,
      integrable_map_measure hg.aestronglyMeasurable (point_measurable c).aemeasurable] at ht
    exact ht
  have hj : Integrable (fun ζ => ‖φ b ζ - φ a ζ‖) (ω 0 1) := by
    simpa only [pow_one] using int_distance a b 1
  have he (c : ℂ) : (∫ x, g x ∂β c) = ∫ ζ, g (point c ζ) ∂ω 0 1 :=
    integral_map (point_measurable c).aemeasurable hg.aestronglyMeasurable
  rw [he,he,← integral_sub (hi b) (hi a),← Real.norm_eq_abs]
  apply (norm_integral_le_integral_norm _).trans
  have hu : (∫ ζ, ‖g (point b ζ) - g (point a ζ)‖ ∂ω 0 1) ≤
      ∫ ζ, L/2 * ‖φ b ζ - φ a ζ‖ ∂ω 0 1 := by
    apply integral_mono_ae ((hi b).sub (hi a)).norm (hj.const_mul _)
    filter_upwards [ae_unit a,ae_unit b,ae_point a,ae_point b] with ζ ha' hb' hpa hpb
    apply (hl _ hpa.1 _ hpb.1).trans
    have hd := chord ha' hb'
    rw [← hpb.2,← hpa.2,← Complex.ofReal_sub,Complex.norm_real] at hd
    linarith [mul_le_mul_of_nonneg_left hd hL]
  rw [integral_const_mul] at hu
  exact hu.trans ((mul_le_mul_of_nonneg_left (mean hr hr1 ha) (by positivity : 0 ≤ L/2)).trans
    (by linarith))

theorem bound {F : ℂ → ℂ} (hF : Differentiable ℂ F) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℝ, 0 < r → r < 1 → ∀ z : ℂ,
      |(∫ x, ChebStability.field F x ∂RadialBase.ν r z) -
       (∫ x, ChebStability.field F x ∂SweepDisk.β z)| ≤ C * sqrt (1-r) := by
  have hf : ContDiff ℝ 1 (ChebStability.field F) := hF.contDiff.real_of_complex
  have hd : ContDiff ℝ 0 (deriv (ChebStability.field F)) := hf.deriv'
  obtain ⟨C,hC⟩ := (isCompact_Icc (a:=(0:ℝ)) (b:=1)).exists_bound_of_continuousOn
    hd.continuous.continuousOn
  have hC' : 0 ≤ C := (norm_nonneg _).trans (hC 0 (Set.left_mem_Icc.mpr zero_le_one))
  refine ⟨C,hC',?_⟩
  intro r hr hr1 z
  refine lipschitz hf.continuous hC' ?_ hr hr1 (u_le z)
  intro x hx y hy
  exact (convex_Icc (0:ℝ) 1).norm_image_sub_le_of_norm_deriv_le
    (fun t _ => hf.differentiable (by norm_num) t) hC hx hy

#print axioms square
#print axioms mean
#print axioms lipschitz
#print axioms RadialField.bound
end RadialField
