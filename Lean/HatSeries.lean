import HatExpansion
import HatPositive

/-! Every power contributes nonnegatively to the energy distance.
The first term controls the squared difference of distribution functions. -/
noncomputable section
open MeasureTheory Real Filter Finset HatPositive ChebUnit TraceEmbedding
namespace HatSeries

variable {μ ν : Measure ℝ} {H J : ℝ}

theorem prefix_bound [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [NullSingletonClass μ] [NullSingletonClass ν]
    (hμ : ∀ᵐ x ∂μ, x ∈ I) (hν : ∀ᵐ y ∂ν, y ∈ I)
    (hi : TraceGood.finiteLog μ) (hj : TraceGood.finiteLog ν) (m : ℕ) :
    (∑ n ∈ range m, diff μ ν (n+1)/(n+1:ℝ)) ≤ LogKernel.gap (emb μ) (emb ν) := by
  apply ge_of_tendsto (gap_series hμ hν hi hj).tendsto_sum_nat
  filter_upwards [eventually_ge_atTop m] with n hn
  exact sum_le_sum_of_subset_of_nonneg (range_mono hn) fun i _ _ =>
    div_nonneg (HatPositive.nonneg hμ hν _) (by positivity)

theorem finite (hμ : Feasible μ H) (hν : Feasible ν J) (m : ℕ) :
    (∑ n ∈ range m, diff μ ν (n+1)/(n+1:ℝ)) ≤ LogKernel.gap (emb μ) (emb ν) := by
  have := hμ.2.1
  have := hν.2.1
  obtain ⟨ha,hi,_⟩ := ChebEnergy.log_energy_bound hμ.positive.le hμ.2
  obtain ⟨hb,hj,_⟩ := ChebEnergy.log_energy_bound hν.positive.le hν.2
  exact prefix_bound hμ.ae hν.ae hi hj m

theorem first (hμ : Feasible μ H) (hν : Feasible ν J) :
    diff μ ν 1 ≤ LogKernel.gap (emb μ) (emb ν) := by
  simpa using finite hμ hν 1

theorem cdf (hμ : Feasible μ H) (hν : Feasible ν J) :
    2 * (∫ t in I, (μ.real (Set.Iic t) - ν.real (Set.Iic t))^2) ≤
      LogKernel.gap (emb μ) (emb ν) := by
  have := hμ.2.1
  have := hν.2.1
  rw [← HatPositive.one hμ.ae hν.ae]
  exact first hμ hν

#print axioms HatSeries.first
#print axioms HatSeries.cdf
end HatSeries

