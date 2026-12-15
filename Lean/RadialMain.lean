import RadialSingleLog
import RadialAnchors

/-! Weighted finite-degree theorem. No existence assumption on
algebraic approximants or on a sequence of exceptional polynomials. -/
noncomputable section
open Real TraceRoots TraceNormalize ChebUnit SweepLimit SweepHeight
open SweepExceptional SweepTests RadialObjective RadialRefund
open scoped Classical
namespace RadialMain

/-- The same positive weights control the total degrees, simultaneous
resultants and the exact unit test, uniformly in the moving orbit. -/
theorem arithmetic {F : ℂ → ℂ} (hF : Differentiable ℂ F) :
    ∃ (C A D : ℝ) (w : P → ℝ), 0 ≤ C ∧ 0 < A ∧ 4 ≤ D ∧
    (∀ p : P, Low F p → 0 < w p) ∧
    (∀ S : Finset P, (∀ p ∈ S, Low F p) → ∑ p ∈ S, w p * p.natDegree ≤ 1) ∧
    ∀ R : P, Factor R →
      (value F - score F R ≤ (2 * log ((R.natDegree:ℝ)+2)+2+2*C)/R.natDegree) ∧
      (value F - score F R ≤ (6+2*C)*exp (-(R.natDegree:ℝ)*rebate R/2)) ∧
      (D ≤ (R.natDegree:ℝ) → score F R ≤ value F + exp (-sqrt R.natDegree) →
        rebate R ≤ A / log R.natDegree) ∧
      (∀ S : Finset P, (∀ p ∈ S, Low F p) → R ∉ S →
        ∑ p ∈ S, w p * (res R p + loss R * total p / 8) ≤
          score F R - value F + (6+2*C)*exp (-(R.natDegree:ℝ)*rebate R/2)) ∧
      (∀ p : P, Low F p → R ≠ p → score F R ≤ value F →
        (R.natDegree:ℝ)*(6+2*C)*exp (-(R.natDegree:ℝ)*rebate R/2) < w p * log 2 →
          |Polynomial.resultant R p R.natDegree p.natDegree| = 1) := by
  obtain ⟨C,hc,hb⟩ := RadialControl.bound hF
  obtain ⟨A,D,ha,hd,hl⟩ := RadialSingleLog.bound hF
  obtain ⟨K,hk⟩ := ChebExceptional.ready hF
  refine ⟨C,A,D,weight F K,hc.1,ha,hd,fun _ hp => (positive hF hk hp).2,
    finite_budget hF hk,?_⟩
  intro R hR
  exact ⟨(hb R hR).1,(hb R hR).2,hl R hR,RadialUnit.finite hF hc hk hR,
    fun _ hp => RadialUnit.unit hF hc hk hR hp⟩

#print axioms arithmetic
end RadialMain
