import TraceAttainDual
import CompactLog
import SmithEnergy

/-!
Attainment and uniqueness for the full half-line problem. The supremum
is over finite logarithmic certificates. No hypothesis identifying it
with an algebraic liminf is needed in the measure-theoretic theorem.
-/
noncomputable section
open MeasureTheory Real TraceNormalize TraceRoots TraceRate TraceConsequences TraceAttainDual
open scoped Classical
namespace TraceAttainment

theorem unclip (μ : ProbabilityMeasure X)
    (ht : ∀ i, 0 ≤ CompactDual.expect (f i) μ) (p : P) (hp : p ≠ 0) :
    (∀ᵐ x : X ∂(μ : Measure X), Polynomial.aeval (x:ℂ) p ≠ 0) ∧
    Integrable (fun x : X => log ‖Polynomial.aeval (x:ℂ) p‖) (μ : Measure X) ∧
    0 ≤ ∫ x : X, log ‖Polynomial.aeval (x:ℂ) p‖ ∂(μ : Measure X) := by
  have := X_nonempty
  have hc : Continuous (fun x : X => Polynomial.aeval (x:ℂ) p) :=
    (p.continuous_aeval.comp Complex.continuous_ofReal).comp continuous_subtype_val
  obtain ⟨ha,hb⟩ := CompactLog.remove (μ := (μ : Measure X)) hc.norm
    (fun _ => norm_nonneg _) (fun n => ht (⟨p,hp⟩, n))
  exact ⟨ha.mono fun _ hx => norm_pos_iff.mp hx,hb⟩

theorem push (μ : ProbabilityMeasure X) (hF : 0 ≤ CompactDual.expect F μ)
    (ht : ∀ i, 0 ≤ CompactDual.expect (f i) μ) :
    admissible ((μ : Measure X).map Subtype.val) ∧
      mean ((μ : Measure X).map Subtype.val) ≤ dualValue := by
  let i : X → ℝ := Subtype.val
  have hi : Continuous i := continuous_subtype_val
  have hmi : AEMeasurable i (μ : Measure X) := hi.measurable.aemeasurable
  have hint : Integrable i (μ : Measure X) :=
    hi.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hc (p : P) : Continuous (fun x : ℝ => Polynomial.aeval (x:ℂ) p) :=
    p.continuous_aeval.comp Complex.continuous_ofReal
  have hm (p : P) : Measurable (fun x : ℝ => log ‖Polynomial.aeval (x:ℂ) p‖) :=
    (hc p).norm.measurable.log
  refine ⟨⟨Measure.isProbabilityMeasure_map hmi,
    ⟨?_,?_,?_,?_⟩,?_⟩,?_⟩
  · apply (ae_map_iff hmi measurableSet_Ici).mpr
    exact Filter.Eventually.of_forall fun x => x.property.1
  · exact (integrable_map_measure measurable_id.aestronglyMeasurable hmi).mpr hint
  · intro p hp
    exact (integrable_map_measure (hm p).aestronglyMeasurable hmi).mpr
      (unclip μ ht p hp).2.1
  · intro p hp
    rw [integral_map hmi (hm p).aestronglyMeasurable]
    exact (unclip μ ht p hp).2.2
  · intro p hp
    have hz : MeasurableSet {x : ℝ | Polynomial.aeval (x:ℂ) p ≠ 0} :=
      (isClosed_eq (hc p) continuous_const).measurableSet.compl
    exact (ae_map_iff hmi hz).mpr (unclip μ ht p hp).1
  · change 0 ≤ ∫ x, dualValue - i x ∂(μ : Measure X) at hF
    rw [integral_sub (integrable_const dualValue) hint, integral_const,
      probReal_univ,one_smul] at hF
    unfold mean
    rw [integral_map (f := fun x : ℝ => x) hmi measurable_id.aestronglyMeasurable]
    exact sub_nonneg.mp hF

theorem attainment :
    ∃ μ : Measure ℝ, admissible μ ∧ mean μ ≤ dualValue := by
  obtain ⟨μ,hF,ht⟩ := simultaneous
  exact ⟨_,push μ hF ht⟩

/-- A probability satisfying the actual polynomial tests minimizes
mean exactly when it is this measure. No external assumptions. -/
theorem unique_minimum :
    ∃ η : Measure ℝ, admissible η ∧ mean η = dualValue ∧ TraceEmbedding.energy η = 0 ∧
      IsCompact η.support ∧ η.support ⊆ Set.Ioc 0 TraceTail.cutoff ∧
      ∀ σ : Measure ℝ, admissible σ →
        dualValue ≤ mean σ ∧ (mean σ = dualValue ↔ σ = η) :=
  unique_at_dual SmithEnergy.smithBound attainment

theorem existsUnique :
    ∃! η : Measure ℝ, admissible η ∧ ∀ σ : Measure ℝ, admissible σ → mean η ≤ mean σ := by
  obtain ⟨η,ha,hv,_,_,_,h⟩ := unique_minimum
  refine ⟨η,⟨ha,fun σ hs => hv.le.trans (h σ hs).1⟩,?_⟩
  rintro σ ⟨hs,hm⟩
  exact (h σ hs).2.mp (le_antisymm ((hm η ha).trans hv.le) (h σ hs).1)

#print axioms unclip
#print axioms push
#print axioms attainment
#print axioms unique_minimum
#print axioms existsUnique
end TraceAttainment
