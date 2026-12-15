import RadialTransport
import HatSeries
import HatTest

/-! Uniform discrepancy of the original complex orbit against every
real-valued test with oscillation and Lipschitz constant at most one.
No exceptional polynomial is excluded from the finite estimate. -/
noncomputable section
open Real MeasureTheory Filter TraceRoots TraceNormalize TraceEmbedding ChebUnit
open SweepHeight SweepConjugates SweepLimit RadialObjective RadialRate RadialTransport
open scoped Classical
namespace RadialUniform

variable {F : ℂ → ℂ} {μ σ : Measure ℝ} {J K : ℝ}

lemma integral_gap (hσ : Feasible σ K) (hμ : Feasible μ J)
    {g : ℝ → ℝ} (hg : LipschitzWith 1 g) :
    2 * ((∫ x, g x ∂σ) - ∫ x, g x ∂μ)^2 ≤ LogKernel.gap (emb σ) (emb μ) := by
  have := hσ.2.1
  have := hμ.2.1
  exact (mul_le_mul_of_nonneg_left (HatTest.bound hσ.ae hμ.ae hg)
    (by norm_num : (0:ℝ) ≤ 2)).trans (HatSeries.cdf hσ hμ)

def modulus (z d : ℝ) := sqrt (2 * sqrt (8*z)) + 1/(d+1) + sqrt (2*z)

theorem finite (hF : Differentiable ℂ F) :
    ∃ C A δ₀ : ℝ, 0 ≤ C ∧ 0 < A ∧ 0 < δ₀ ∧
    ∀ (R : P) (hR : Factor R) (δ : ℝ), 0 < δ → δ ≤ δ₀ →
      score F R + budget C R ≤ value F + δ →
    ∀ (μ : Measure ℝ) (J : ℝ), Attains F μ J →
    ∀ f : ℂ → ℝ, Test f →
      |(∫ z, f z ∂(orbit R hR : Measure ℂ)) - ∫ x : ℝ, f (x:ℂ) ∂μ| ≤
        modulus (A / log (log (1/δ))) R.natDegree := by
  obtain ⟨C,A,δ₀,hc,ha,h₀,h⟩ := RadialRate.finite hF
  refine ⟨C,A,δ₀,hc,ha,h₀,?_⟩
  intro R hR δ hδ hs he μ J hμ f hf
  obtain ⟨_,hd,hg⟩ := (h R hR).2 δ hδ hs he
  let z := A / log (log (1/δ))
  have hl : loss R ≤ sqrt (8*z) := by
    rw [← abs_of_nonneg (loss_nonneg R),← sqrt_sq_eq_abs]
    apply sqrt_le_sqrt
    unfold z
    linarith [(ChebPair.discr hR).1]
  have hσ : Feasible (row (scale R) R) (allowance (scale R) R) :=
    RadialRepair.feasible hR (RadialRate.pos hR) (RadialRate.lt hR)
  have hi : |(∫ x, realPart f x ∂row (scale R) R) - ∫ x, realPart f x ∂μ| ≤
      sqrt (2*z) := by
    rw [← sqrt_sq_eq_abs]
    apply sqrt_le_sqrt
    unfold z
    linarith [integral_gap hσ hμ.1 (lip hf),hg μ J hμ]
  have ht := RadialTransport.bound hR hf (RadialRate.pos hR) (RadialRate.lt hR)
  rw [scale,RadialScale.gap (RadialScale.one_le hR)] at ht
  exact (abs_sub_le _ _ _).trans (add_le_add (ht.trans (add_le_add
    (sqrt_le_sqrt (mul_le_mul_of_nonneg_left hl (by norm_num))) le_rfl)) hi)

#print axioms integral_gap
#print axioms finite
end RadialUniform
