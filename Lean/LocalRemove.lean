import ChebPotTests
import ChebUnit

/-! Passing from all logarithmic lower cutoffs of a single continuous
function on the unit interval to its finite logarithmic integral. -/
noncomputable section
open MeasureTheory Filter Real Polynomial TraceRoots TraceNormalize
open ChebPotTests
namespace LocalRemove
variable {μ : Measure ℝ} [IsProbabilityMeasure μ]

theorem continuous_test (hs : μ.support ⊆ ChebUnit.I) {b : ℝ} {f : ℝ → ℂ}
    (hf : Continuous f)
    (h : ∀ n : ℕ, b ≤ ∫ x : ℝ, log (max (exp (-(n:ℝ))) ‖f x‖) ∂μ) :
    (∀ᵐ x : ℝ ∂μ, f x ≠ 0) ∧ Integrable (fun x => log ‖f x‖) μ ∧
      b ≤ ∫ x, log ‖f x‖ ∂μ := by
  have hμ := Measure.isProbabilityMeasure_map (μ:=μ) hf.measurable.aemeasurable
  have hi : Integrable (clip 0 0) (μ.map f) := by
    rw [integrable_map_measure (clip_cont _ _).aestronglyMeasurable hf.measurable.aemeasurable]
    have hae : ∀ᵐ x ∂μ, x ∈ ChebUnit.I := Filter.mem_of_superset Measure.support_mem_ae hs
    have hj : IntegrableOn (clip 0 0 ∘ f) ChebUnit.I μ :=
      ((clip_cont _ _).comp hf).continuousOn.integrableOn_compact isCompact_Icc
    rwa [IntegrableOn,Measure.restrict_eq_self_of_ae_mem hae] at hj
  have hc (n : ℕ) : b ≤ ∫ z, clip 0 n z ∂μ.map f := by
    rw [integral_map hf.measurable.aemeasurable (clip_cont _ _).aestronglyMeasurable]
    simpa only [clip,zero_sub,norm_neg] using h n
  obtain ⟨ha,hb,hd⟩ := ChebPotTests.remove hi hc
  have hm : Measurable (fun z : ℂ => log ‖0-z‖) :=
    (continuous_const.sub continuous_id).norm.measurable.log
  rw [integrable_map_measure hm.aestronglyMeasurable hf.measurable.aemeasurable] at hb
  rw [ChebSweep.U,integral_map hf.measurable.aemeasurable hm.aestronglyMeasurable] at hd
  have hz : ∀ᵐ x ∂μ, (0:ℂ) ≠ f x :=
    (ae_map_iff hf.measurable.aemeasurable
      (isOpen_ne_fun continuous_const continuous_id).measurableSet).mp ha
  refine ⟨hz.mono (fun _ hx => Ne.symm hx),?_,?_⟩
  · simpa only [Function.comp_def,zero_sub,norm_neg] using hb
  simpa only [zero_sub,norm_neg] using hd

theorem test (hs : μ.support ⊆ ChebUnit.I) {H : ℝ} {p : P} (_hp : Factor p)
    (h : ∀ n : ℕ, -H * (p.natDegree:ℝ) ≤
      ∫ x : ℝ, log (max (exp (-(n:ℝ))) ‖aeval (x:ℂ) p‖) ∂μ) :
    (∀ᵐ x : ℝ ∂μ, aeval (x:ℂ) p ≠ 0) ∧
    Integrable (fun x : ℝ => log ‖aeval (x:ℂ) p‖) μ ∧
    -H * (p.natDegree:ℝ) ≤ ∫ x : ℝ, log ‖aeval (x:ℂ) p‖ ∂μ :=
  continuous_test hs (p.continuous_aeval.comp Complex.continuous_ofReal) h

#print axioms continuous_test
#print axioms test
end LocalRemove

