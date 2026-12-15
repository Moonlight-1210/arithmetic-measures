import TraceEmpirical
import TraceNormalize
import SmithEnergy
import Mathlib.MeasureTheory.Measure.FiniteMeasureProd

noncomputable section
open MeasureTheory Filter Polynomial TraceRoots TraceExceptions TraceNormalize TraceEmpirical
open Real SmithEnergy
open scoped Classical ENNReal Topology
namespace TraceRepulsion

/-- A continuous nonnegative bounded minorant of the negative chordal log.
The factor vanishing on the diagonal makes it valid for finite root sets
even with the convention that real log at zero is zero. -/
def cut (N : ℕ) (p : ℝ × ℝ) : ℝ :=
  min 1 (N * |p.1-p.2|) * trunc N p

lemma cut_cont (N : ℕ) : Continuous (cut N) := by
  have hc : Continuous (fun p : ℝ×ℝ => kernel (@feature N) p.1 p.2) := by
    unfold kernel
    exact continuous_finsetSum _ (fun w _ =>
      ((cont_feature w).comp continuous_fst).mul ((cont_feature w).comp continuous_snd))
  have ht : Continuous (trunc N) := by simpa only [feature_eq] using hc
  exact Continuous.mul (by fun_prop) ht

lemma cut_nn (N : ℕ) (p : ℝ×ℝ) : 0 ≤ cut N p :=
  mul_nonneg (le_min zero_le_one (by positivity)) (trunc_nonneg _ _)

lemma cut_trunc (N : ℕ) (p : ℝ×ℝ) : cut N p ≤ trunc N p :=
  mul_le_of_le_one_left (trunc_nonneg _ _) (min_le_left _ _)

lemma cut_le (N : ℕ) (p : ℝ×ℝ) : cut N p ≤ L p := by
  by_cases h : p.1 = p.2
  · have he : cut N p = 0 := by simp [cut,h]
    exact he.le.trans (L_nonneg p)
  exact (cut_trunc _ _).trans ((trunc_mono p).ge_of_tendsto (trunc_limit h) N)

lemma tendsto_cut (p : ℝ×ℝ) (hp : p.1 ≠ p.2) :
    Tendsto (fun n => cut n p) atTop (𝓝 (L p)) := by
  have ht : Tendsto (fun n => trunc n p) atTop (𝓝 (L p)) := trunc_limit hp
  apply ht.congr'
  have hx := abs_pos.mpr (sub_ne_zero.mpr hp)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (1/|p.1-p.2|))] with n hn
  rw [cut,min_eq_left ((div_le_iff₀ hx).mp hn),one_mul]

def boundedCut (N : ℕ) : BoundedContinuousFunction (ℝ×ℝ) ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (cut N) (cut_cont N) (trunc N (0,0))
    (fun p => by
      rw [Real.norm_eq_abs,abs_of_nonneg (cut_nn N p)]
      exact (cut_trunc _ _).trans (maximal N 0 p.1 p.2))

lemma weak_cut {ρ σ : ℕ → ProbabilityMeasure ℝ} {μ ν : ProbabilityMeasure ℝ}
    (hr : Tendsto ρ atTop (𝓝 μ)) (hs : Tendsto σ atTop (𝓝 ν)) (N : ℕ) :
    Tendsto (fun n => ∫ p, cut N p ∂(ρ n : Measure ℝ).prod (σ n : Measure ℝ))
      atTop (𝓝 (∫ p, cut N p ∂(μ : Measure ℝ).prod (ν : Measure ℝ))) := by
  have ht : Tendsto (fun n => (ρ n).prod (σ n)) atTop (𝓝 (μ.prod ν)) :=
    ProbabilityMeasure.continuous_prod.continuousAt.tendsto.comp (hr.prodMk_nhds hs)
  exact ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp ht (boundedCut N)

variable {μ : Measure ℝ} [IsProbabilityMeasure μ]

lemma ae_distinct [NullSingletonClass μ] :
    ∀ᵐ p : ℝ×ℝ ∂μ.prod μ, p.1 ≠ p.2 := by
  rw [ae_iff]
  change μ.prod μ {p : ℝ×ℝ | ¬ p.1 ≠ p.2} = 0
  simp only [not_not]
  rw [Measure.prod_apply (measurableSet_eq_fun measurable_fst measurable_snd)]
  have hz (x : ℝ) : Prod.mk x ⁻¹' {p : ℝ × ℝ | p.1 = p.2} = {x} := by
    ext y
    simp [eq_comm]
  simp [hz]

lemma cut_integral_limit [NullSingletonClass μ] (ha : Integrable a μ)
    (hl : TraceGood.finiteLog μ) :
    Tendsto (fun n => ∫ p, cut n p ∂μ.prod μ) atTop
      (𝓝 (2 * (∫ x, a x ∂μ) - 2 * TraceEmbedding.energy μ)) := by
  have h₁ := ha.comp_fst μ
  have h₂ := ha.comp_snd μ
  unfold TraceGood.finiteLog at hl
  have hi : Integrable L (μ.prod μ) := (h₁.add h₂).sub (hl.const_mul 2)
  have he : (∫ p, L p ∂μ.prod μ) = 2 * (∫ x, a x ∂μ) - 2 * TraceEmbedding.energy μ := by
    unfold L TraceEmbedding.energy
    rw [integral_sub (by exact h₁.add h₂) (hl.const_mul 2),integral_const_mul,
      integral_add h₁ h₂,integral_fun_fst a,integral_fun_snd a,probReal_univ,one_smul]
    ring
  rw [← he]
  apply tendsto_integral_of_dominated_convergence L (fun n => (cut_cont n).aestronglyMeasurable) hi
  · exact fun n => Eventually.of_forall fun p => by
      rw [Real.norm_eq_abs,abs_of_nonneg (cut_nn _ _)]
      exact cut_le _ _
  exact ae_distinct.mono tendsto_cut

#print axioms weak_cut
#print axioms cut_integral_limit
end TraceRepulsion

