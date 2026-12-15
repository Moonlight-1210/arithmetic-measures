import ChebResponse
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli

/-!
Uniform sequential compactness on the unit interval of restrictions of
the bounded Lipschitz directions. The limit is extended to the line by
the continuous projection onto the interval.
-/

open Filter ChebUnit
open scoped Topology

namespace ChebLipschitz

def ball : Set (ℝ → ℝ) :=
  {g | LipschitzWith 1 g ∧ ∀ x ∈ ChebUnit.I, |g x| ≤ 1}

theorem compact (g : ℕ → ℝ → ℝ) (hg : ∀ n, g n ∈ ball) :
    ∃ (u : ℕ → ℕ) (f : ℝ → ℝ), StrictMono u ∧ Continuous f ∧
      TendstoUniformlyOn (g ∘ u) f atTop ChebUnit.I := by
  let G : ℕ → BoundedContinuousFunction I ℝ := fun n =>
    BoundedContinuousFunction.mkOfCompact
      ⟨fun x : I => g n x,(hg n).1.continuous.comp continuous_subtype_val⟩
  have hr : ∀ (f : BoundedContinuousFunction I ℝ) (x : I), f ∈ Set.range G → f x ∈ Set.Icc (-1:ℝ) 1 := by
    rintro _ x ⟨n,rfl⟩
    exact abs_le.mp ((hg n).2 _ x.property)
  have he : Equicontinuous ((↑) : Set.range G → I → ℝ) := by
    intro x
    refine Metric.equicontinuousAt_iff.mpr fun ε hε => ⟨ε,hε,?_⟩
    rintro y hy ⟨_,n,rfl⟩
    have hd := (hg n).1.dist_le_mul (x:ℝ) (y:ℝ)
    rw [NNReal.coe_one, one_mul] at hd
    exact hd.trans_lt (show dist x y < ε by rwa [dist_comm])
  have hc := BoundedContinuousFunction.arzela_ascoli _ isCompact_Icc (Set.range G) hr he
  obtain ⟨F,_,u,hu,ht⟩ := hc.tendsto_subseq
    (show ∀ n, G n ∈ closure (Set.range G) from
      fun n => subset_closure (Set.mem_range_self n))
  refine ⟨u,F ∘ ChebPass.clip,hu,F.continuous.comp ChebPass.clip_cont,?_⟩
  have hv := BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp ht
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  filter_upwards [Metric.tendstoUniformly_iff.mp hv ε hε] with n hn
  intro x hx
  rw [Function.comp_apply,ChebPass.clip,Set.projIcc_of_mem _ hx]
  exact hn ⟨x,hx⟩

#print axioms compact

end ChebLipschitz
