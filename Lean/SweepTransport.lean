import SweepDisk
import SweepMoment

/-!
The truncated square displacement under the interval sweep is bounded
by the radial defect. Compactness of the target interval then suffices
to transfer arbitrary bounded continuous test functions.
-/
noncomputable section
open MeasureTheory Filter TraceCircleMeasure ChebBernstein SweepBase SweepMobius
open SweepInterval
open scoped Classical
namespace SweepTransport

lemma near {a b : ℂ} (ha : ‖a‖ = 1) (hb : 1/3 ≤ ‖b‖) :
    ‖J a - J b‖ ≤ ‖a-b‖ := by
  have ha' : a ≠ 0 := norm_ne_zero_iff.mp (by rw [ha]; norm_num)
  have hp : 0 < ‖b‖ := by linarith
  have hc : ‖a*b-1‖ ≤ 4*‖b‖ := by
    apply (norm_sub_le _ _).trans
    rw [norm_mul,ha,one_mul,norm_one]
    linarith
  rw [J_diff ha' (norm_pos_iff.mp hp),norm_div,norm_mul,norm_mul,norm_mul,
    Complex.norm_ofNat,ha,mul_one,div_le_iff₀ (by positivity)]
  exact mul_le_mul_of_nonneg_left hc (norm_nonneg _)

lemma cost_int (z : ℂ) :
    Integrable (fun x : ℝ => (min 1 ‖(x:ℂ)-z‖)^2) (β (u z)) := by
  apply (integrable_const (1:ℝ)).mono' (by fun_prop)
  filter_upwards with x
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  exact pow_le_one₀ (by positivity) (min_le_left _ _)

theorem estimate (z : ℂ) :
    (∫ x : ℝ, (min 1 ‖(x:ℂ)-z‖)^2 ∂β (u z)) ≤ 9/8 * defect z := by
  rcases le_total (1/3) ‖u z‖ with h|h
  · have hm : Measurable (fun x : ℝ => (min 1 ‖(x:ℂ)-z‖)^2) := by fun_prop
    have hi := cost_int z
    rw [β,integrable_map_measure hm.aestronglyMeasurable
      (point_measurable _).aemeasurable] at hi
    rw [β,integral_map (point_measurable _).aemeasurable hm.aestronglyMeasurable]
    apply le_trans _ (show defect z ≤ 9/8 * defect z by linarith [defect_nonneg z])
    rw [defect,← SweepMoment.variance (u_le z)]
    apply integral_mono_ae hi (SweepMoment.variance_int _)
    filter_upwards [ae_unit (u z),ae_point (u z)] with ζ ha hp
    have he := near ha h
    rw [J_u] at he
    change (min 1 ‖(point (u z) ζ:ℂ)-z‖)^2 ≤ _
    rw [hp.2]
    exact pow_le_pow_left₀ (by positivity) ((min_le_right _ _).trans he) 2
  have hu : (∫ x : ℝ, (min 1 ‖(x:ℂ)-z‖)^2 ∂β (u z)) ≤
      ∫ _ : ℝ, (1:ℝ) ∂β (u z) :=
    integral_mono (cost_int z) (integrable_const _) fun _ =>
      pow_le_one₀ (by positivity) (min_le_left _ _)
  rw [integral_const,probReal_univ,one_smul] at hu
  unfold defect
  nlinarith [norm_nonneg (u z)]

theorem bound (z : ℂ) :
    (∫ x : ℝ, (min 1 ‖(x:ℂ)-z‖)^2 ∂β (u z)) ≤ 2 * defect z :=
  (estimate z).trans (by linarith [defect_nonneg z])

lemma pointwise (f : BoundedContinuousFunction ℂ ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ z : ℂ, ∀ x ∈ Set.Icc (0:ℝ) 1,
      ‖f z - f (x:ℂ)‖ ≤ ε + L * (min 1 ‖(x:ℂ)-z‖)^2 := by
  have hk := (isCompact_Icc (a:=(0:ℝ)) (b:=1)).image Complex.continuous_ofReal
  obtain ⟨δ,hδ,h⟩ := Metric.mem_uniformity_dist.mp
    (hk.uniformContinuousAt_of_continuousAt f (fun _ _ => f.continuous.continuousAt)
      (Metric.dist_mem_uniformity hε))
  let r := min 1 δ
  have hr : 0 < r := by unfold r; positivity
  let L := 2*‖f‖/r^2
  have hL : 0 ≤ L := by unfold L; positivity
  refine ⟨L,hL,?_⟩
  intro z x hx
  rcases lt_or_ge ‖(x:ℂ)-z‖ δ with he|he
  · have hn : dist (f (x:ℂ)) (f z) < ε :=
      h (show dist (x:ℂ) z < δ by rwa [dist_eq_norm]) ⟨x,hx,rfl⟩
    rw [dist_comm,dist_eq_norm] at hn
    exact hn.le.trans (le_add_of_nonneg_right (by positivity))
  have hm : r ≤ min 1 ‖(x:ℂ)-z‖ := min_le_min le_rfl he
  have hub : ‖f z - f (x:ℂ)‖ ≤ 2*‖f‖ := by
    apply (norm_sub_le _ _).trans
    rw [two_mul]
    exact add_le_add (f.norm_coe_le_norm _) (f.norm_coe_le_norm _)
  have heq : L*r^2 = 2*‖f‖ := div_mul_cancel₀ _ (pow_pos hr 2).ne'
  rw [← heq] at hub
  exact hub.trans ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.le hm 2) hL).trans
    (le_add_of_nonneg_left hε.le))

theorem test (f : BoundedContinuousFunction ℂ ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℂ, |f z - ∫ x : ℝ, f (x:ℂ) ∂SweepDisk.β z| ≤ ε + C*defect z := by
  unfold SweepDisk.β
  obtain ⟨L,hL,hl⟩ := pointwise f hε
  refine ⟨L*2,by positivity,?_⟩
  intro z
  have hi : Integrable (fun x : ℝ => f (x:ℂ)) (β (u z)) := by
    apply (integrable_const ‖f‖).mono'
      ((f.continuous.comp Complex.continuous_ofReal).aestronglyMeasurable)
    exact Eventually.of_forall fun x => f.norm_coe_le_norm (x:ℂ)
  have he : f z - (∫ x : ℝ, f (x:ℂ) ∂β (u z)) =
      ∫ x : ℝ, f z - f (x:ℂ) ∂β (u z) := by
    rw [integral_sub (integrable_const _) hi,integral_const,probReal_univ,one_smul]
  rw [he,← Real.norm_eq_abs]
  apply (norm_integral_le_integral_norm _).trans
  have hu := integral_mono_ae ((integrable_const (f z)).sub hi).norm
    ((integrable_const ε).add ((cost_int z).const_mul L))
    ((ae_interval (u z)).mono (fun x hx => hl z x hx))
  simp only [Pi.add_apply,Pi.sub_apply] at hu
  rw [integral_add (integrable_const _) ((cost_int z).const_mul L),integral_const_mul,
    integral_const,probReal_univ,one_smul] at hu
  rw [mul_assoc L]
  exact hu.trans (add_le_add_right (mul_le_mul_of_nonneg_left (bound z) hL) _)

#print axioms estimate
#print axioms bound
#print axioms pointwise
#print axioms test
end SweepTransport
