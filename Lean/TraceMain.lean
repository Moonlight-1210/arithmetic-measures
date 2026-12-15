import TraceLimit
import TraceArcsineFour

/-! Entry points. Only the two statements with the cofinite algebraic
liminf use the arithmetic approximation direction of the trace theorem. -/
noncomputable section
open MeasureTheory TraceRate TraceNormalize TraceConsequences TraceEmbedding
  TraceLimit TraceAlgebraic Real
open scoped Classical
namespace TraceMain

theorem value_range : 1 ≤ dualValue ∧ dualValue < 2 :=
  ⟨dual_one,TraceArcsineFour.dual_lt_two⟩

theorem variational :
    IsLeast (mean '' {μ : Measure ℝ | admissible μ}) dualValue :=
  ⟨⟨optimal,property.1,TraceLimit.mean_eq⟩,by
    rintro _ ⟨μ,hm,rfl⟩
    exact weak_dual hm⟩

theorem minimizer : ∃! μ : Measure ℝ,
    admissible μ ∧ ∀ ν : Measure ℝ, admissible ν → mean μ ≤ mean ν :=
  TraceAttainment.existsUnique

theorem zero_energy : energy (optimal : Measure ℝ) = 0 :=
  (identify property.1 property.2).2.1

theorem quantitative {μ : Measure ℝ} (hm : admissible μ)
    {δ : ℝ} (hδ : 0 < δ) (hs : δ ≤ δ₀) (hn : mean μ ≤ dualValue + δ) :
    0 ≤ energy μ ∧
    energy μ ≤ TraceRate.constant (dualValue+1) / log (log (1/δ)) ∧
    LogKernel.gap (emb μ) (emb (optimal : Measure ℝ)) ≤
      4*(TraceRate.constant (dualValue+1) / log (log (1/δ))) := by
  have := hm.1
  obtain ⟨ha,hi,he⟩ := SmithEnergy.Global.energy_bound hm
  exact ⟨he,near_minimum dual_sup.sharp hm.2.1 hi hδ hs hn,
    SmithEnergy.Global.gap dual_sup.sharp hm property.1 hδ hs hn
      (property.2.trans (le_add_of_nonneg_right hδ.le))⟩

theorem conjecture_9_1 (h : Approximation) :
    ∃! μ : Measure ℝ, admissible μ ∧ IsCompact μ.support ∧
      (mean μ : EReal) = traceLimit := by
  rw [equality_iff_approximation.mpr h]
  refine ⟨optimal, ⟨property.1,(identify property.1 property.2).2.2.1,
    congrArg (fun r : ℝ => (r : EReal)) TraceLimit.mean_eq⟩, ?_⟩
  rintro μ ⟨hm,_,hv⟩
  exact (identify hm (EReal.coe_le_coe_iff.mp hv.le)).1

theorem conjecture_9_2 (h : Approximation) {μ : Measure ℝ}
    (hm : admissible μ) (hv : (mean μ : EReal) = traceLimit) :
    energy μ = 0 := by
  rw [equality_iff_approximation.mpr h] at hv
  exact (identify hm (EReal.coe_le_coe_iff.mp hv.le)).2.1

#print axioms value_range
#print axioms variational
#print axioms minimizer
#print axioms zero_energy
#print axioms quantitative
#print axioms conjecture_9_1
#print axioms conjecture_9_2
end TraceMain
