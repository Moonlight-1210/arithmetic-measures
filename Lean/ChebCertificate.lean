import ChebDual
import ChebEnergy

/-!
An exact probability certificate with an automatic energy inequality.
The lower bound is normalized by the actual degree of every polynomial. -/
noncomputable section
open MeasureTheory Real Filter ChebProduct Polynomial TraceEmbedding
open scoped Classical
namespace ChebCertificate
variable {K : Set ℝ} {H : ℝ}

lemma push {μ : ProbabilityMeasure K} (h : ChebDual.Tests μ H) :
    ChebEnergy.Tests ((μ : Measure K).map Subtype.val) H := by
  have hi : AEMeasurable (Subtype.val : K → ℝ) (μ : Measure K) :=
    measurable_subtype_coe.aemeasurable
  have hc (p : TraceRoots.P) : Continuous (fun x : ℝ => Polynomial.aeval (x:ℂ) p) :=
    p.continuous_aeval.comp Complex.continuous_ofReal
  have hm (p : TraceRoots.P) : Measurable (fun x : ℝ => log ‖Polynomial.aeval (x:ℂ) p‖) :=
    (hc p).norm.measurable.log
  refine ⟨Measure.isProbabilityMeasure_map hi,fun p hp => ⟨?_,?_⟩,fun p hp => ?_⟩
  · exact (integrable_map_measure (hm p).aestronglyMeasurable hi).mpr (h p hp).2.1
  · rw [integral_map hi (hm p).aestronglyMeasurable]
    exact (h p hp).2.2
  · have hz : MeasurableSet {x : ℝ | Polynomial.aeval (x:ℂ) p ≠ 0} :=
      (isClosed_eq (hc p) continuous_const).measurableSet.compl
    exact (ae_map_iff hi hz).mpr (h p hp).1

lemma lower (hk : IsCompact K) {μ : Measure ℝ} (hm : ChebEnergy.Tests μ H)
    (hs : μ.support ⊆ K) : Lower K H := by
  have := hm.1
  have hae : ∀ᵐ x ∂μ, x ∈ K :=
    (show ∀ᵐ x ∂μ, x ∈ μ.support from Measure.support_mem_ae).mono fun _ hx => hs hx
  intro p hp
  obtain ⟨y,hy,hz⟩ := (hae.and (hm.2.2 p hp)).exists
  obtain ⟨x,hx,hx'⟩ := hk.exists_isMaxOn ⟨y,hy⟩
    (p.continuous_aeval.comp Complex.continuous_ofReal).norm.continuousOn
  have hu (t : ℝ) (ht : t ∈ K) : ‖aeval (t:ℂ) p‖ ≤ ‖aeval (x:ℂ) p‖ := hx' ht
  have hn := (norm_pos_iff.mpr hz).trans_le (hu y hy)
  refine ⟨x,hx,(Real.le_log_iff_exp_le hn).mp ?_⟩
  have hi := integral_mono_ae (hm.2.1 p hp).1 (integrable_const (log ‖aeval (x:ℂ) p‖))
    ((hae.and (hm.2.2 p hp)).mono fun y h => log_le_log (norm_pos_iff.mpr h.2) (hu y h.1))
  rw [integral_const,probReal_univ,one_smul] at hi
  exact (hm.2.1 p hp).2.trans hi

theorem alternative (hk : IsCompact K) (hH : 0 ≤ H) :
    Lower K H ↔ ∃ μ : Measure ℝ, μ.support ⊆ K ∧ ChebEnergy.Tests μ H ∧
      NullSingletonClass μ ∧ TraceGood.finiteLog μ ∧ -2*H ≤ energy μ := by
  refine ⟨fun h => ?_,fun ⟨_,hs,hm,_⟩ => lower hk hm hs⟩
  obtain ⟨μ,hμ⟩ := ChebDual.certificate hk h
  have ht := push hμ
  refine ⟨_,?_,ht,ChebEnergy.log_energy_bound hH ht⟩
  apply Measure.support_subset_of_isClosed hk.isClosed
  exact (ae_map_iff measurable_subtype_coe.aemeasurable hk.measurableSet).mpr
    (Eventually.of_forall fun x : K => x.property)

#print axioms push
#print axioms lower
#print axioms alternative
end ChebCertificate
