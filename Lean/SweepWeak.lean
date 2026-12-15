import SweepDouble
import TraceRepulsionKernel
import ChebRigidity

/-!
For each fixed cutoff the logarithmic product integral is continuous in
the two interval probabilities. Removing the cutoff at an optimizer uses
its finite logarithmic energy and its absence of atoms.
-/

noncomputable section
open MeasureTheory Filter Real SweepDouble ChebUnit
open scoped Topology

namespace SweepWeak

def bounded (N : ℕ) : BoundedContinuousFunction (ℝ × ℝ) ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun p => min 0 (clip N p))
    (continuous_const.min (continuous_clip N)) (N:ℝ) fun p => by
      have hl : -(N:ℝ) ≤ clip N p := by
        simpa only [clip,log_exp] using log_le_log (exp_pos (-(N:ℝ))) (le_max_left _ |p.1-p.2|)
      rw [Real.norm_eq_abs]
      exact abs_le.mpr ⟨le_min (neg_nonpos.mpr (Nat.cast_nonneg _)) hl,
        (min_le_left _ _).trans (Nat.cast_nonneg _)⟩

lemma bounded_eq {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : μ.support ⊆ I) (hν : ν.support ⊆ I) (N : ℕ) :
    (∫ p, bounded N p ∂μ.prod ν) = ∫ p, clip N p ∂μ.prod ν := by
  have hm : ∀ᵐ x ∂μ, x ∈ I := mem_of_superset Measure.support_mem_ae hμ
  have hn : ∀ᵐ y ∂ν, y ∈ I := mem_of_superset Measure.support_mem_ae hν
  have hp : ∀ᵐ p ∂μ.prod ν, p ∈ I ×ˢ I := by
    rw [Measure.ae_prod_iff_ae_ae (show MeasurableSet {p : ℝ × ℝ | p ∈ I ×ˢ I}
      from measurableSet_Icc.prod measurableSet_Icc)]
    exact hm.mono fun _ hx => hn.mono fun _ hy => ⟨hx,hy⟩
  apply integral_congr_ae
  filter_upwards [hp] with p h
  have hd : |p.1-p.2| ≤ 1 :=
    abs_le.mpr ⟨by linarith [h.1.1,h.2.2],by linarith [h.1.2,h.2.1]⟩
  have hl : clip N p ≤ 0 := log_nonpos (le_trans (exp_pos _).le (le_max_left _ _))
    (max_le (exp_le_one_iff.mpr (neg_nonpos.mpr (Nat.cast_nonneg _))) hd)
  exact min_eq_right hl

theorem weak {ρ σ : ℕ → ProbabilityMeasure ℝ} {μ ν : ProbabilityMeasure ℝ}
    (hρ : ∀ n, (ρ n : Measure ℝ).support ⊆ I)
    (hσ : ∀ n, (σ n : Measure ℝ).support ⊆ I)
    (hμ : (μ : Measure ℝ).support ⊆ I) (hν : (ν : Measure ℝ).support ⊆ I)
    (hr : Tendsto ρ atTop (𝓝 μ)) (hs : Tendsto σ atTop (𝓝 ν)) (N : ℕ) :
    Tendsto (fun n => ∫ p, clip N p ∂(ρ n : Measure ℝ).prod (σ n : Measure ℝ))
      atTop (𝓝 (∫ p, clip N p ∂(μ : Measure ℝ).prod (ν : Measure ℝ))) := by
  have ht : Tendsto (fun n => (ρ n).prod (σ n)) atTop (𝓝 (μ.prod ν)) :=
    ProbabilityMeasure.continuous_prod.continuousAt.tendsto.comp (hr.prodMk_nhds hs)
  rw [← bounded_eq hμ hν N]
  exact (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp ht (bounded N)).congr'
    (Eventually.of_forall fun n => bounded_eq (hρ n) (hσ n) N)

lemma remove {μ : Measure ℝ} [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (hi : TraceGood.finiteLog μ) :
    Tendsto (fun N => ∫ p, clip N p ∂μ.prod μ) atTop (𝓝 (TraceEmbedding.energy μ)) := by
  unfold TraceEmbedding.energy
  apply tendsto_integral_of_dominated_convergence (fun p : ℝ × ℝ => abs (log |p.1-p.2|))
    (fun N => (continuous_clip N).aestronglyMeasurable) hi.abs
  · intro N
    filter_upwards [TraceRepulsion.ae_distinct (μ:=μ)] with p hp
    rw [Real.norm_eq_abs,clip]
    rcases le_total (exp (-(N:ℝ))) |p.1-p.2| with h|h
    · rw [max_eq_right h]
    have hl := log_le_log (abs_pos.mpr (sub_ne_zero.mpr hp)) h
    rw [log_exp] at hl
    rw [max_eq_left h,log_exp,abs_of_nonpos (neg_nonpos.mpr (Nat.cast_nonneg N))]
    exact (neg_le_neg hl).trans (neg_le_abs _)
  filter_upwards [TraceRepulsion.ae_distinct (μ:=μ)] with p hp
  have ht : Tendsto (fun N : ℕ => exp (-(N:ℝ))) atTop (𝓝 0) :=
    tendsto_exp_neg_atTop_nhds_zero.comp tendsto_natCast_atTop_atTop
  apply tendsto_const_nhds.congr'
  filter_upwards [ht.eventually (gt_mem_nhds (abs_pos.mpr (sub_ne_zero.mpr hp)))] with N hN
  rw [clip,max_eq_right hN.le]

theorem limit {μ : Measure ℝ} {F : ℂ → ℂ} {H : ℝ} (hF : Differentiable ℂ F)
    (hμ : Attains F μ H) :
    Tendsto (fun N => ∫ p, clip N p ∂μ.prod μ) atTop (𝓝 (-2*H)) := by
  have := hμ.1.2.1
  obtain ⟨hd,hi,_⟩ := ChebEnergy.log_energy_bound hμ.1.positive.le hμ.1.2
  have he : TraceEmbedding.energy μ = -2*H := by linarith [ChebUnit.zero hF hμ.1 hμ.2.le]
  rw [← he]
  exact remove hi

#print axioms weak
#print axioms remove
#print axioms limit

end SweepWeak
