import ChebExceptional

/-!
Two simultaneous summability inequalities. They share the same positive
weights, which depend on the external field and the exceptional orbits.
-/
noncomputable section
open Real Filter MeasureTheory TraceNormalize TraceRoots ChebUnit
open scoped Classical Topology
namespace ChebExceptional

variable {F : ℂ → ℂ} {C H : ℝ} {μ : Measure ℝ}

theorem total_slack (hF : Differentiable ℂ F) (h : Ready F C) (ht : Feasible μ H)
    (S : Finset P) (hs : ∀ R ∈ S, Low F R) :
    ∑ R ∈ S, weight F C R * slack μ H R ≤ objective F μ H - ChebUnit.value F := by
  have he : ∀ᶠ b in 𝓝[<] (ChebUnit.value F),
      ∀ R ∈ S, ChebUnit.value F - b ≤ deficit F R / 4 :=
    (eventually_all_finset S).mpr fun R hR => near (hs R hR)
  have hh : Tendsto (fun b => objective F μ H - b) (𝓝[<] (ChebUnit.value F))
      (𝓝 (objective F μ H - ChebUnit.value F)) :=
    (continuous_const.sub continuous_id).continuousWithinAt
  apply le_of_tendsto_of_tendsto tendsto_const_nhds hh
  filter_upwards [self_mem_nhdsWithin,he] with b hb hg
  obtain ⟨B,hB⟩ := h.2 b hb
  have hw (R) (hR : R ∈ S) := coefficient h.1 (hs R hR) hB (hg R hR)
  have hsub : S ⊆ B.s := by
    intro R hR
    have hp := (hw R hR).2.1.trans_le (hw R hR).2.2
    by_contra e
    exact hp.ne' (B.outside R e)
  have hn (R) (hr : R ∈ B.s) : 0 ≤ slack μ H R := by
    unfold slack
    linarith [(ht.2.2.1 R (B.factor _ hr).irred.ne_zero).2]
  apply le_trans _ (ChebContact.total hB.mass ht hF hB.upper)
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hsub
    (fun p hp _ => mul_nonneg (B.nonneg p) (hn p hp)))
  exact Finset.sum_le_sum fun R hR =>
    mul_le_mul_of_nonneg_right (hw R hR).2.2 (hn R (hsub hR))

/-- No assumption about the existence of any algebraic approximants. -/
theorem estimates (hF : Differentiable ℂ F) :
    ∃ C : ℝ, 1 ≤ C ∧ (∀ R : P, Low F R → 0 < cost F C R ∧ 0 < weight F C R) ∧
    ∀ S : Finset P, (∀ R ∈ S, Low F R) →
      (∑ R ∈ S, weight F C R * R.natDegree ≤ 1) ∧
      ∀ (μ : Measure ℝ) (H : ℝ), Feasible μ H →
        ∑ R ∈ S, weight F C R * slack μ H R ≤ objective F μ H - ChebUnit.value F := by
  obtain ⟨C,h⟩ := ready hF
  exact ⟨C,h.1,fun _ => positive h,fun S hs => ⟨finite_budget h S hs,
    fun _ _ ht => total_slack hF h ht S hs⟩⟩

#print axioms total_slack
#print axioms estimates
end ChebExceptional
end
