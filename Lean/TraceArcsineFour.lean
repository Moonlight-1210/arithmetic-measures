import TraceNormalizeValue
import Mathlib.MeasureTheory.Topology
/-!
The arcsine law on [0,4] is an admissible competitor of mean two.
It charges all neighbourhoods of zero, contradicting the support gap
if two were a sharp finite dual value. No external theorem is needed.
-/
noncomputable section
open Real Filter Metric MeasureTheory TraceRoots TraceArcsine TraceMajorant TraceMajorant.Avg
open TraceCircleMeasure TraceNormalize
open scoped Classical Topology ENNReal
namespace TraceArcsineFour

def point (u : ℂ) : ℝ := 2 + 2*u.re

lemma cont : Continuous point := by unfold point; fun_prop

def law : Measure ℝ := (ω 0 1).map point

instance : IsProbabilityMeasure law :=
  Measure.isProbabilityMeasure_map cont.measurable.aemeasurable

lemma on_sphere : ∀ᵐ u ∂ω 0 1, u ∈ sphere (0:ℂ) |(1:ℝ)| := by
  rw [ae_iff]
  change ω 0 1 (sphere (0:ℂ) |(1:ℝ)|)ᶜ = 0
  rw [ω,Measure.smul_apply,Measure.map_apply (continuous_circleMap _ _).measurable
    isClosed_sphere.measurableSet.compl]
  have he : circleMap 0 1 ⁻¹' (sphere (0:ℂ) |(1:ℝ)|)ᶜ = ∅ := by
    ext t
    simp [mem_sphere_iff_norm,norm_circleMap_zero]
  rw [he,measure_empty,smul_zero]

lemma transfer : ae (ω 0 1) ≤ onCircle := by
  have := no_atom 0 (show (0:ℝ) < 1 by norm_num)
  have h := ae_restrict_le_codiscreteWithin (μ:=ω 0 1)
    (isClosed_sphere (x:=(0:ℂ)) (ε:=|(1:ℝ)|)).measurableSet
  rwa [Measure.restrict_eq_self_of_ae_mem on_sphere] at h

lemma point_eq (u : ℂ) : (arc u:ℂ) = 2*(point u:ℂ) := by
  unfold arc point
  push_cast
  ring

lemma ae_kernel (z : ℂ) : ∀ᵐ u ∂ω 0 1, (point u:ℂ) ≠ z ∧
    log ‖(point u:ℂ)-z‖ = G (2*z) u - log 2 := by
  filter_upwards [(ae_G (2*z)).filter_mono transfer] with u hu
  rw [point_eq] at hu
  have hn : (point u:ℂ) ≠ z := fun h => hu.1 (congrArg (2*·) h)
  refine ⟨hn,?_⟩
  rw [hu.2,← mul_sub,norm_mul,show ‖(2:ℂ)‖=2 by norm_num,
    log_mul two_ne_zero (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hn))]
  ring

instance : NullSingletonClass law := by
  constructor
  intro x
  rw [law,Measure.map_apply cont.measurable (measurableSet_singleton _)]
  have he : ∀ᵐ u ∂ω 0 1, point u ≠ x :=
    (ae_kernel x).mono fun _ hu h => hu.1 (congrArg Complex.ofReal h)
  change ω 0 1 {u | point u = x} = 0
  simpa only [ae_iff,ne_eq,not_not] using he

lemma nonnegative : ∀ᵐ x ∂law, 0 ≤ x := by
  apply (ae_map_iff cont.measurable.aemeasurable measurableSet_Ici).mpr
  filter_upwards [on_sphere] with u hu
  have hn : ‖u‖ = 1 := by simpa [mem_sphere_iff_norm] using hu
  have h := (abs_le.mp ((Complex.abs_re_le_norm u).trans hn.le)).1
  unfold point
  linarith

lemma first : Integrable (fun x : ℝ => x) law := by
  rw [law,integrable_map_measure (g:=fun x : ℝ => x) measurable_id.aestronglyMeasurable
    cont.measurable.aemeasurable]
  exact int_circle cont.measurable cont.continuousOn.circleIntegrable'

lemma mean : TraceRate.mean law = 2 := by
  have hr : Avg Complex.re 0 := by
    refine ⟨Complex.continuous_re.continuousOn.circleIntegrable',?_⟩
    change circleAverage (Complex.reCLM ∘ id) 0 1 = 0
    rw [Complex.reCLM.circleAverage_comp_comm
      (show CircleIntegrable id (0:ℂ) 1 from circleIntegrable_id _ _),
      (differentiable_id (𝕜:=ℂ)).diffContOnCl.circleAverage]
    simp
  rw [TraceRate.mean,law,integral_map (f:=fun x : ℝ => x)
    cont.measurable.aemeasurable measurable_id.aestronglyMeasurable]
  change (∫ u, point u ∂ω 0 1) = 2
  rw [avg_circle _ _ cont.measurable]
  unfold point
  simpa only [mul_zero,add_zero] using ((Avg.const 2).add (hr.scale 2)).2

lemma zero_mem : 0 ∈ law.support := by
  rw [Measure.mem_support_iff_forall]
  intro U hU
  obtain ⟨ε,hε,he⟩ := Metric.mem_nhds_iff.mp hU
  refine lt_of_lt_of_le ?_ (measure_mono he)
  rw [law,Measure.map_apply cont.measurable measurableSet_ball,ω,Measure.smul_apply,
    Measure.map_apply (continuous_circleMap _ _).measurable
      (cont.measurable measurableSet_ball),Measure.restrict_apply
      ((continuous_circleMap _ _).measurable (cont.measurable measurableSet_ball)),
    smul_eq_mul]
  apply ENNReal.mul_pos (ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top)
  apply ne_of_gt
  apply Measure.measure_pos_of_mem_nhds volume (x:=π)
  apply inter_mem _ (Ioc_mem_nhds pi_pos (by linarith [pi_pos]))
  have hc := (cont.comp (continuous_circleMap 0 1)).continuousAt (x:=π)
  have hp : point (circleMap 0 1 π) = 0 := by
    norm_num [point,circleMap_zero_re]
  have hh : ball (0:ℝ) ε ∈ 𝓝 ((point ∘ circleMap 0 1) π) := by
    rw [Function.comp_apply,hp]
    exact ball_mem_nhds _ hε
  exact hc.preimage_mem_nhds hh

lemma linear_test (z : ℂ) :
    Integrable (fun x : ℝ => log ‖(x:ℂ)-z‖) law ∧
    0 ≤ ∫ x : ℝ, log ‖(x:ℂ)-z‖ ∂law := by
  let f := fun x : ℝ => log ‖(x:ℂ)-z‖
  have hm : Measurable f := by unfold f; fun_prop
  have hg : Measurable (G (2*z)) := by unfold G; fun_prop
  have hi := int_circle hg (avg_G (2*z)).1
  have he : f ∘ point =ᵐ[ω 0 1] (fun u => G (2*z) u - log 2) :=
    (ae_kernel z).mono fun _ hu => hu.2
  change Integrable f law ∧ 0 ≤ ∫ x, f x ∂law
  rw [law,integrable_map_measure hm.aestronglyMeasurable cont.measurable.aemeasurable,
    integral_map cont.measurable.aemeasurable hm.aestronglyMeasurable]
  refine ⟨(hi.sub (integrable_const (log 2))).congr he.symm,?_⟩
  change 0 ≤ ∫ u, (f ∘ point) u ∂ω 0 1
  rw [integral_congr_ae he,integral_sub hi (integrable_const _),integral_const,
    probReal_univ,one_smul,avg_circle _ _ hg,(avg_G (2*z)).2]
  unfold J
  exact sub_nonneg.mpr ((le_add_of_nonneg_right posLog_nonneg).trans
    (le_add_of_nonneg_right posLog_nonneg))

def rootSum (s : Multiset ℂ) (x : ℝ) := (s.map fun z => log ‖(x:ℂ)-z‖).sum

lemma root_test (s : Multiset ℂ) :
    Integrable (rootSum s) law ∧ 0 ≤ ∫ x, rootSum s x ∂law := by
  induction s using Multiset.induction_on with
  | empty => simp [show rootSum 0 = fun _ => 0 by ext; simp [rootSum]]
  | cons z s ih =>
    have he : rootSum (z ::ₘ s) = fun x : ℝ => log ‖(x:ℂ)-z‖ + rootSum s x := by
      ext x
      simp [rootSum]
    rw [he,integral_add (linear_test z).1 ih.1]
    exact ⟨(linear_test z).1.add ih.1,add_nonneg (linear_test z).2 ih.2⟩

lemma test (p : P) (hp : p ≠ 0) :
    Integrable (fun x : ℝ => log ‖Polynomial.aeval (x:ℂ) p‖) law ∧
    0 ≤ ∫ x : ℝ, log ‖Polynomial.aeval (x:ℂ) p‖ ∂law := by
  have he : (fun x : ℝ => log ‖Polynomial.aeval (x:ℂ) p‖) =ᵐ[law]
      (fun x => logLead p + rootSum (p.aroots ℂ) x) := by
    filter_upwards [TraceTail.offRoots_of_diffuse (μ:=law) p hp] with x hx
    have hn : (x:ℂ) ∉ p.aroots ℂ := fun hw => hx (Polynomial.mem_aroots.mp hw).2
    rw [fact_eval]
    exact (lead_log_multiset p hp x _ hn).2
  obtain ⟨hi,hl⟩ := root_test (p.aroots ℂ)
  refine ⟨((integrable_const _).add hi).congr he.symm,?_⟩
  rw [integral_congr_ae he,integral_add (integrable_const _) hi,integral_const,
    probReal_univ,one_smul]
  exact add_nonneg (lead_nonneg hp) hl

theorem arithmetic : TraceSupport.Arithmetic law :=
  ⟨nonnegative,first,fun p hp => (test p hp).1,fun p hp => (test p hp).2⟩

theorem admissible : TraceConsequences.admissible law :=
  TraceConsequences.diffuse_admissible.mpr arithmetic

/-- Strict upper bound on the unnormalized dual supremum. -/
theorem dual_lt_two : dualValue < 2 := by
  have h := weak_dual admissible
  rw [mean] at h
  refine lt_of_le_of_ne h ?_
  intro he
  let H := max dualValue (4*TraceSupport.C)+1
  have hH : dualValue < H := lt_add_of_le_of_pos (le_max_left _ _) zero_lt_one
  have hc : 4*TraceSupport.C ≤ H := (lt_add_of_le_of_pos (le_max_right _ _) zero_lt_one).le
  have hl : 0 < dualValue := zero_lt_one.trans_le dual_one
  have hlog := log_pos ((one_lt_div hl).mpr hH)
  have hC := TraceSupport.C_nn
  have hu := dual_sup.zero_gap arithmetic (mean.trans he.symm) hH hc zero_mem
  rw [abs_zero] at hu
  exact (not_lt_of_ge hu) (by positivity)

#print axioms zero_mem
#print axioms arithmetic
#print axioms dual_lt_two
end TraceArcsineFour
end

