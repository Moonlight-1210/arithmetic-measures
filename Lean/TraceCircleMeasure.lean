import TraceGood
import LogKernel

/-!
Normalized Borel measure on a circle and its logarithmic energies.
Fubini integrability includes touching and coincident circles, and allows
any first measure of finite first moment.
-/
noncomputable section
open MeasureTheory Real Filter Set
open scoped Classical ENNReal
namespace TraceCircleMeasure

def ω (z : ℂ) (r : ℝ) : Measure ℂ :=
  (ENNReal.ofReal (2*π))⁻¹ •
    (volume.restrict (Ioc 0 (2*π))).map (circleMap z r)

lemma pi₂ : 0 < 2*π := by positivity

instance (z : ℂ) (r : ℝ) : IsProbabilityMeasure (ω z r) := by
  constructor
  rw [ω,Measure.smul_apply,Measure.map_apply (continuous_circleMap _ _).measurable
    MeasurableSet.univ,preimage_univ,Measure.restrict_apply_univ,Real.volume_Ioc,
    sub_zero,smul_eq_mul]
  exact ENNReal.inv_mul_cancel (ENNReal.ofReal_ne_zero_iff.mpr pi₂) ENNReal.ofReal_ne_top

lemma no_atom (z : ℂ) {r : ℝ} (hr : 0 < r) : NullSingletonClass (ω z r) := by
  constructor
  intro w
  rw [ω,Measure.smul_apply,Measure.map_apply (continuous_circleMap _ _).measurable
    (measurableSet_singleton _),
    ((countable_singleton w).preimage_circleMap z hr.ne').measure_zero _,smul_zero]

lemma int_circle {f : ℂ → ℝ} {z : ℂ} {r : ℝ} (hm : Measurable f)
    (hi : CircleIntegrable f z r) : Integrable f (ω z r) := by
  apply Integrable.smul_measure _ (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_ne_zero_iff.mpr pi₂))
  rw [integrable_map_measure hm.aestronglyMeasurable
    (continuous_circleMap _ _).measurable.aemeasurable]
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le pi₂.le).mp hi

lemma avg_circle {f : ℂ → ℝ} (z : ℂ) (r : ℝ) (hm : Measurable f) :
    (∫ x, f x ∂ω z r) = circleAverage f z r := by
  rw [ω,integral_smul_measure,integral_map (continuous_circleMap _ _).measurable.aemeasurable
    hm.aestronglyMeasurable,ENNReal.toReal_inv,ENNReal.toReal_ofReal pi₂.le,
    Real.circleAverage,intervalIntegral.integral_of_le pi₂.le]

lemma tail_int (z : ℂ) (r : ℝ) :
    Integrable (fun x => log (LogKernel.d x)) (ω z r) := by
  have hc : Continuous (fun x => log (LogKernel.d x)) := by
    unfold LogKernel.d
    fun_prop (disch := intro; positivity)
  exact int_circle hc.measurable hc.continuousOn.circleIntegrable'

lemma first_int (z : ℂ) (r : ℝ) : Integrable (fun x => ‖x‖) (ω z r) :=
  int_circle continuous_norm.measurable continuous_norm.continuousOn.circleIntegrable'

lemma log_int (x w : ℂ) (t : ℝ) : Integrable (fun y => log ‖x-y‖) (ω w t) := by
  simp_rw [norm_sub_rev x]
  exact int_circle (by fun_prop) (circleIntegrable_log_norm_sub_const _)

lemma potential (x w : ℂ) {t : ℝ} (ht : 0 < t) :
    (∫ y, log ‖x-y‖ ∂ω w t) = log (max t ‖x-w‖) := by
  simp_rw [norm_sub_rev x]
  rw [avg_circle w t (by fun_prop),TracePoisson.circle_potential _ _ _ ht]

lemma absolute (x w : ℂ) {t : ℝ} (ht : 0 < t) :
    (∫ y, ‖log ‖x-y‖‖ ∂ω w t) ≤ 2*‖x‖ + 2*(∫ y, ‖y‖ ∂ω w t) - log t := by
  have hi := log_int x w t
  have hj := (first_int w t).const_mul (2:ℝ)
  have hk : Integrable (fun y => 2*‖x‖ + 2*‖y‖) (ω w t) :=
    (integrable_const _).add hj
  have hd : Integrable (fun y => 2*‖x‖ + 2*‖y‖ - log ‖x-y‖) (ω w t) :=
    hk.sub hi
  have hp (y : ℂ) : ‖log ‖x-y‖‖ ≤ 2*‖x‖ + 2*‖y‖ - log ‖x-y‖ := by
    rw [Real.norm_eq_abs]
    apply abs_le.mpr
    constructor <;> linarith [Real.log_le_self (norm_nonneg (x-y)),norm_sub_le x y,
      norm_nonneg x,norm_nonneg y]
  have hu := integral_mono hi.norm hd hp
  rw [integral_sub hk hi,integral_add (integrable_const _) hj,integral_const_mul 2 (fun y : ℂ => ‖y‖),
    integral_const,probReal_univ,one_smul,potential x w ht] at hu
  exact hu.trans (sub_le_sub_left (Real.log_le_log ht (le_max_left _ _)) _)

lemma mixed_good (ν : Measure ℂ) [IsFiniteMeasure ν]
    (hν : Integrable (fun x => ‖x‖) ν) (w : ℂ) {t : ℝ} (ht : 0 < t) :
    LogKernel.good ν (ω w t) := by
  have hm : AEStronglyMeasurable (fun p : ℂ × ℂ => log ‖p.1-p.2‖) (ν.prod (ω w t)) := by
    apply Measurable.aestronglyMeasurable
    fun_prop
  apply (integrable_prod_iff hm).mpr
  refine ⟨Eventually.of_forall (fun x => log_int x w t),?_⟩
  have hh : Integrable (fun x => 2*‖x‖ + 2*(∫ y, ‖y‖ ∂ω w t) - log t) ν :=
    ((hν.const_mul _).add (integrable_const _)).sub (integrable_const _)
  apply hh.mono' hm.norm.integral_prod_right'
  refine Eventually.of_forall fun x => ?_
  rw [Real.norm_eq_abs,abs_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
  exact absolute x w ht

lemma mixed_energy (ν : Measure ℂ) [IsFiniteMeasure ν]
    (hν : Integrable (fun x => ‖x‖) ν) (w : ℂ) {t : ℝ} (ht : 0 < t) :
    LogKernel.energy ν (ω w t) = ∫ x, log (max t ‖x-w‖) ∂ν := by
  unfold LogKernel.energy
  rw [integral_prod _ (mixed_good ν hν w ht)]
  exact integral_congr_ae (Eventually.of_forall fun x => potential x w ht)

lemma circle_good (z w : ℂ) {r t : ℝ} (_hr : 0 < r) (ht : 0 < t) :
    LogKernel.good (ω z r) (ω w t) :=
  mixed_good _ (first_int z r) w ht

lemma circle_energy (z w : ℂ) {r t : ℝ} (_hr : 0 < r) (ht : 0 < t) :
    LogKernel.energy (ω z r) (ω w t) = TracePoisson.pair z w r t := by
  rw [mixed_energy _ (first_int z r) w ht,avg_circle _ _ (by fun_prop)]
  unfold TracePoisson.pair
  simp_rw [TracePoisson.circle_potential _ _ _ ht,norm_sub_rev w]

#print axioms mixed_good
#print axioms mixed_energy
#print axioms circle_good
#print axioms circle_energy
#print axioms no_atom
end TraceCircleMeasure
end

