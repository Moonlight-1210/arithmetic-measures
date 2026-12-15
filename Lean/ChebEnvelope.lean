import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Topology.Sequences

/-! An envelope derivative from two comparison inequalities and convergence
of the slopes of the moving optimizers. Only punctured limits are needed. -/

open Filter
open scoped Topology

namespace ChebEnvelope
variable {f m : ℝ → ℝ} {a : ℝ}

theorem local_derivative
    (h : ∀ᶠ t in 𝓝[≠] (0:ℝ), t * m t ≤ f t - f 0 ∧ f t - f 0 ≤ t * a)
    (hl : Tendsto m (𝓝[≠] 0) (𝓝 a)) : HasDerivAt f a 0 := by
  apply hasDerivAt_iff_tendsto_slope_left_right.mpr
  constructor
  · have hm := hl.mono_left (nhdsLT_le_nhdsNE 0)
    have hb : ∀ᶠ t in 𝓝[<] (0:ℝ), a ≤ slope f 0 t ∧ slope f 0 t ≤ m t := by
      filter_upwards [h.filter_mono (nhdsLT_le_nhdsNE 0),self_mem_nhdsWithin] with t ht hn
      have ht' : t < 0 := hn
      rw [slope_def_field,sub_zero,le_div_iff_of_neg' ht',div_le_iff_of_neg' ht']
      exact ht.symm
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hm
      (hb.mono fun _ ht => ht.1) (hb.mono fun _ ht => ht.2)
  · have hm := hl.mono_left (nhdsGT_le_nhdsNE 0)
    have hb : ∀ᶠ t in 𝓝[>] (0:ℝ), m t ≤ slope f 0 t ∧ slope f 0 t ≤ a := by
      filter_upwards [h.filter_mono (nhdsGT_le_nhdsNE 0),self_mem_nhdsWithin] with t ht hn
      have ht' : 0 < t := hn
      rw [slope_def_field,sub_zero,le_div_iff₀' ht',div_le_iff₀' ht']
      exact ht
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hm tendsto_const_nhds
      (hb.mono fun _ ht => ht.1) (hb.mono fun _ ht => ht.2)

theorem derivative
    (h : ∀ t : ℝ, t * m t ≤ f t - f 0 ∧ f t - f 0 ≤ t * a)
    (hlim : ∀ t : ℕ → ℝ, Tendsto t atTop (𝓝 0) →
      Tendsto (fun n => m (t n)) atTop (𝓝 a)) : HasDerivAt f a 0 := by
  have hm : Tendsto m (𝓝 0) (𝓝 a) := tendsto_nhds_iff_seq_tendsto.mpr hlim
  exact local_derivative (Eventually.of_forall h) (hm.mono_left nhdsWithin_le_nhds)

#print axioms local_derivative
#print axioms derivative

end ChebEnvelope
