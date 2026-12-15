import RadialObjective
import RadialScale
import RadialCross

/-! Finite degree estimates for unrestricted conjugates. The degree
term covers all arithmetic tests at once. It can be combined with
any excess in the original score, even a negative one. -/
noncomputable section
open Real MeasureTheory Filter TraceRoots TraceNormalize TraceEmbedding TraceUniqueness
open ChebUnit SweepHeight SweepLimit RadialObjective
open scoped Classical Topology
namespace RadialRate

def budget (C : ℝ) (R : P) :=
  (C + 4 + 4 * log ((R.natDegree:ℝ)+1)) / R.natDegree

def scale (R : P) := RadialScale.radius R.natDegree

variable {F : ℂ → ℂ} {R S : P} {r C K : ℝ}

lemma pos (hR : Factor R) : 0 < scale R := RadialScale.pos (RadialScale.one_le hR)
lemma lt (hR : Factor R) : scale R < 1 := RadialScale.lt (RadialScale.one_le hR)

theorem approx (hc : Control F C) (hR : Factor R) :
    Feasible (row (scale R) R) (allowance (scale R) R) ∧
    objective F (row (scale R) R) (allowance (scale R) R) ≤ score F R + budget C R :=
  ⟨RadialRepair.feasible hR (pos hR) (lt hR),
    (hc.2 R hR _ (pos hR) (lt hR)).trans (add_le_add le_rfl (RadialScale.budget hR hc.1))⟩

theorem finite (hF : Differentiable ℂ F) :
    ∃ C A δ₀ : ℝ, 0 ≤ C ∧ 0 < A ∧ 0 < δ₀ ∧
      ∀ R : P, Factor R → value F ≤ score F R + budget C R ∧
      ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ → score F R + budget C R ≤ value F + δ →
      0 < log (log (1/δ)) ∧
      log |(R.discr:ℝ)| / (R.natDegree:ℝ)^2 + loss R ^ 2 / 8 ≤ A / log (log (1/δ)) ∧
      ∀ (μ : Measure ℝ) (J : ℝ), Attains F μ J →
        LogKernel.gap (emb (row (scale R) R)) (emb μ) ≤ 4 * (A / log (log (1/δ))) := by
  obtain ⟨C,hc⟩ := control hF
  obtain ⟨A,δ₀,hA,h₀,h⟩ := quantitative hF
  refine ⟨C,A,δ₀,hc.1,hA,h₀,?_⟩
  intro R hR
  obtain ⟨ht,hu⟩ := approx hc hR
  refine ⟨(lower hF ht).trans hu,?_⟩
  intro δ hδ hs he
  obtain ⟨hl,hq⟩ := h δ hδ hs
  refine ⟨hl,(RadialEnergy.gain hR (pos hR) (lt hR)).trans
    (hq _ _ ht (hu.trans he)).2,?_⟩
  intro μ J hμ
  have hv := midpoint_objective hF ht hμ.1
  have hb := (ChebMidpoint.pair zero_lt_one ht.1 hμ.1.1 ht.positive.le hμ.1.positive.le
    ht.2 hμ.1.2).2.2.1
  exact hb.trans (mul_le_mul_of_nonneg_left ((hq _ _ (ht.midpoint hμ.1)
    (by linarith [hμ.2])).2) (by norm_num))

theorem cross (hF : Differentiable ℂ F) :
    ∃ C A δ₀ : ℝ, 0 ≤ C ∧ 0 < A ∧ 0 < δ₀ ∧
    ∀ r : ℝ, 0 < r → r < 1 → ∀ R S : P, Factor R → Factor S →
    ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
    (score F R + error C r R + (score F S + error C r S))/2 ≤ value F + δ →
    pairCost R S + loss R * loss S / 8 ≤ 2 * (A / log (log (1/δ))) := by
  obtain ⟨C,hc⟩ := control hF
  obtain ⟨A,δ₀,hA,h₀,h⟩ := quantitative hF
  refine ⟨C,A,δ₀,hc.1,hA,h₀,?_⟩
  intro r hr hr1 R S hR hS δ hδ hs he
  have ht : Feasible (row r R) (allowance r R) := RadialRepair.feasible hR hr hr1
  have hu : Feasible (row r S) (allowance r S) := RadialRepair.feasible hS hr hr1
  have hv := midpoint_objective hF ht hu
  exact (RadialCross.cross hR hS hr hr1).trans (mul_le_mul_of_nonneg_left
    ((h δ hδ hs).2 _ _ (ht.midpoint hu) (by
      linarith [hc.2 R hR r hr hr1,hc.2 S hS r hr hr1])).2 (by norm_num))

/-- A moving finite list is permitted. Weights and normalization
are independent of the moving polynomial. -/
theorem fixed (hF : Differentiable ℂ F) :
    ∃ C K : ℝ, 0 ≤ C ∧ 1 ≤ K ∧
    (∀ p : P, SweepExceptional.Low F p → 0 < SweepExceptional.weight F K p) ∧
    ∀ R : P, Factor R → ∀ S : Finset P, (∀ p ∈ S, SweepExceptional.Low F p) → R ∉ S →
    ∑ p ∈ S, SweepExceptional.weight F K p * fixedCost (scale R) R p ≤
      score F R + budget C R - value F := by
  obtain ⟨C,hc⟩ := control hF
  obtain ⟨K,hk⟩ := ChebExceptional.ready hF
  refine ⟨C,K,hc.1,hk.1,fun _ hp => (SweepExceptional.positive hF hk hp).2,?_⟩
  intro R hR S hs hn
  exact (RadialObjective.fixed hF hc hk hR (pos hR) (lt hR) S hs hn).trans
    (sub_le_sub (add_le_add le_rfl (RadialScale.budget hR hc.1)) le_rfl)

#print axioms approx
#print axioms finite
#print axioms cross
#print axioms fixed
end RadialRate
