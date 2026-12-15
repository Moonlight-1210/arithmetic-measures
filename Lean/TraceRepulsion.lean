import TraceRepulsionFinite

noncomputable section
open MeasureTheory Filter Polynomial TraceRoots TraceExceptions TraceNormalize TraceEmpirical
open Real SmithEnergy
open scoped Classical ENNReal Topology
namespace TraceRepulsion

variable {R S : ℕ → P} {μ : ProbabilityMeasure ℝ}
  [NullSingletonClass (μ : Measure ℝ)]
  (hR : ∀ n, Target (R n)) (hS : ∀ n, Target (S n))
  (hwR : Tendsto (fun n => law (R n) (hR n)) atTop (𝓝 μ))
  (hwS : Tendsto (fun n => law (S n) (hS n)) atTop (𝓝 μ))
  (hA_R : Tendsto (fun n => ∫ x, a x ∂(law (R n) (hR n) : Measure ℝ)) atTop
    (𝓝 (∫ x, a x ∂(μ : Measure ℝ))))
  (hA_S : Tendsto (fun n => ∫ x, a x ∂(law (S n) (hS n) : Measure ℝ)) atTop
    (𝓝 (∫ x, a x ∂(μ : Measure ℝ))))
  (ha : Integrable a (μ : Measure ℝ))
  (hl : TraceGood.finiteLog (μ : Measure ℝ))
  (he : TraceEmbedding.energy (μ : Measure ℝ) = 0)

include hR hS hwR hwS hA_R hA_S ha hl in
/-- Upper semicontinuity along pairs of algebraic root distributions.
This includes overlapping arrays, without a degree-growth condition. -/
theorem pair_upper {b : ℝ} (hb : TraceEmbedding.energy (μ : Measure ℝ) < b) :
    ∀ᶠ n in atTop, pair (R n) (S n) < b := by
  obtain ⟨N,hN⟩ := ((cut_integral_limit ha hl).eventually
    (lt_mem_nhds (show 2 * (∫ x, a x ∂(μ : Measure ℝ)) - 2 * b <
      2 * (∫ x, a x ∂(μ : Measure ℝ)) - 2 * TraceEmbedding.energy (μ : Measure ℝ)
      by linarith))).exists
  have h : (∫ x, a x ∂(μ : Measure ℝ)) + (∫ x, a x ∂(μ : Measure ℝ)) -
      (∫ p, cut N p ∂(μ : Measure ℝ).prod (μ : Measure ℝ)) < 2 * b := by
    linarith
  filter_upwards [((hA_R.add hA_S).sub (weak_cut hwR hwS N)).eventually
    (gt_mem_nhds h)] with n hn
  linarith [pair_cut (hR n) (hS n) N]

include hR hS hwR hwS hA_R hA_S ha hl he in
theorem pair_tendsto : Tendsto (fun n => pair (R n) (S n)) atTop (𝓝 0) := by
  refine tendsto_order.mpr ⟨fun b hb => Eventually.of_forall (fun n =>
    hb.trans_le (pair_nn (hR n) (hS n))),fun b hb => ?_⟩
  exact pair_upper hR hS hwR hwS hA_R hA_S ha hl (he.trans_lt hb)

include hR hwR hA_R ha hl he in
theorem discr_tendsto :
    Tendsto (fun n => log |((R n).discr : ℝ)| / ((R n).natDegree : ℝ)^2)
      atTop (𝓝 0) := by
  apply (pair_tendsto hR hR hwR hwR hA_R hA_R ha hl he).congr'
  exact Eventually.of_forall fun n => pair_discr (hR n)

theorem resultant_tendsto {R S : ℕ → P} {μ : ProbabilityMeasure ℝ}
    [NullSingletonClass (μ : Measure ℝ)]
    (hR : ∀ n, Target (R n)) (hS : ∀ n, Target (S n))
    (hne : ∀ᶠ n in atTop, R n ≠ S n)
    (hwR : Tendsto (fun n => law (R n) (hR n)) atTop (𝓝 μ))
    (hwS : Tendsto (fun n => law (S n) (hS n)) atTop (𝓝 μ))
    (hA_R : Tendsto (fun n => ∫ x, a x ∂(law (R n) (hR n) : Measure ℝ)) atTop
      (𝓝 (∫ x, a x ∂(μ : Measure ℝ))))
    (hA_S : Tendsto (fun n => ∫ x, a x ∂(law (S n) (hS n) : Measure ℝ)) atTop
      (𝓝 (∫ x, a x ∂(μ : Measure ℝ))))
    (ha : Integrable a (μ : Measure ℝ)) (hl : TraceGood.finiteLog (μ : Measure ℝ))
    (he : TraceEmbedding.energy (μ : Measure ℝ) = 0) :
    Tendsto (fun n => log |((resultant (R n) (S n) (R n).natDegree
      (S n).natDegree : ℤ) : ℝ)| / (((R n).natDegree : ℝ) * (S n).natDegree))
      atTop (𝓝 0) := by
  apply (pair_tendsto hR hS hwR hwS hA_R hA_S ha hl he).congr'
  exact hne.mono fun n hn => pair_resultant (hR n) (hS n) hn

#print axioms pair_upper
#print axioms pair_tendsto
#print axioms discr_tendsto
#print axioms resultant_tendsto
end TraceRepulsion
