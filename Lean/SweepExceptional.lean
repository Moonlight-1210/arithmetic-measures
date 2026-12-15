import SweepForced

/-! Discriminant-dependent bounds on all exceptional complex orbits.
Here the objective is the Green height plus the swept field. -/
noncomputable section
open Real MeasureTheory Filter TraceRoots TraceNormalize ChebUnit ChebStability
open SweepLimit
open ChebExceptional (Ready ListAt slack ready)
open scoped Classical Topology
namespace SweepExceptional

def deficit (F : ℂ → ℂ) (R : P) := ChebUnit.value F - score F R

structure Low (F : ℂ → ℂ) (R : P) : Prop where
  factor : Factor R
  pos : 0 < deficit F R

def radius (F : ℂ → ℂ) (C : ℝ) (R : P) :=
  min (1/2) (deficit F R / (2*C))

def cost (F : ℂ → ℂ) (C : ℝ) (R : P) :=
  2*log (1/radius F C R) - (log |(R.discr:ℝ)| + 2*logLead R)/R.natDegree

def weight (F : ℂ → ℂ) (C : ℝ) (R : P) := (deficit F R/4)/cost F C R

variable {F : ℂ → ℂ} {C b H : ℝ} {R : P} {B : Block} {μ : Measure ℝ}

lemma near (hR : Low F R) :
    ∀ᶠ b in 𝓝[<] (ChebUnit.value F), ChebUnit.value F - b ≤ deficit F R / 4 := by
  have h := hR.pos
  filter_upwards [(lt_mem_nhds (show ChebUnit.value F - deficit F R / 4 <
    ChebUnit.value F by linarith)).filter_mono (nhdsWithin_le_nhds)] with b hb
  linarith

/-- A discriminant-dependent lower bound on the coefficient of every
exceptional factor in each certificate close enough to the threshold. -/
theorem coefficient (hF : Differentiable ℂ F) (hC : 1 ≤ C) (hR : Low F R) (hB : ListAt F C b B)
    (hb : ChebUnit.value F - b ≤ deficit F R / 4) :
    0 < cost F C R ∧ 0 < weight F C R ∧ weight F C R ≤ B.w R := by
  have hc : 0 < C := by linarith
  have hp := hR.pos
  have ht : 0 < radius F C R := by unfold radius; positivity
  have ht1 : radius F C R ≤ 1 := (min_le_left _ _).trans (by norm_num)
  have hv : radius F C R * (2*C) ≤ deficit F R :=
    (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  have hf := SweepForced.basic hF hB hR.factor ht ht1
  have hu : deficit F R / 4 ≤ cost F C R * B.w R := by
    unfold cost
    have hd : deficit F R = ChebUnit.value F - score F R := rfl
    linarith
  have hc' := pos_of_mul_pos_left ((show 0 < deficit F R/4 by positivity).trans_le hu)
    (B.nonneg R)
  refine ⟨hc',div_pos (by positivity) hc',?_⟩
  rw [weight,div_le_iff₀ hc',mul_comm]
  exact hu

theorem positive (hF : Differentiable ℂ F) (h : Ready F C) (hR : Low F R) :
    0 < cost F C R ∧ 0 < weight F C R := by
  obtain ⟨b,hb,hn⟩ := ((show ∀ᶠ b in 𝓝[<] (ChebUnit.value F), b < ChebUnit.value F from self_mem_nhdsWithin).and (near hR)).exists
  obtain ⟨B,hB⟩ := h.2 b hb
  have hl := coefficient hF h.1 hR hB hn
  exact ⟨hl.1,hl.2.1⟩

/-- Summability over arbitrary finite sublists, using each orbit's
own gap and discriminant. -/
theorem finite_budget (hF : Differentiable ℂ F) (h : Ready F C) (S : Finset P) (hs : ∀ R ∈ S, Low F R) :
    ∑ R ∈ S, weight F C R * R.natDegree ≤ 1 := by
  have he : ∀ᶠ b in 𝓝[<] (ChebUnit.value F),
      ∀ R ∈ S, ChebUnit.value F - b ≤ deficit F R / 4 :=
    (eventually_all_finset S).mpr fun R hR => near (hs R hR)
  obtain ⟨b,hb,hn⟩ := ((show ∀ᶠ b in 𝓝[<] (ChebUnit.value F), b < ChebUnit.value F from self_mem_nhdsWithin).and he).exists
  obtain ⟨B,hB⟩ := h.2 b hb
  have hw (R) (hR : R ∈ S) := coefficient hF h.1 (hs R hR) hB (hn R hR)
  have hsub : S ⊆ B.s := by
    intro R hR
    have hp := (hw R hR).2.1.trans_le (hw R hR).2.2
    by_contra e
    exact hp.ne' (B.outside R e)
  rw [← hB.mass,TraceBridge.mass]
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hsub
    (fun p _ _ => mul_nonneg (B.nonneg p) (Nat.cast_nonneg _)))
  exact Finset.sum_le_sum fun R hR =>
    mul_le_mul_of_nonneg_right (hw R hR).2.2 (Nat.cast_nonneg _)

/-- The logarithmic slack at a low orbit is controlled linearly by
the excess in the variational problem. -/
theorem slack_bound (hF : Differentiable ℂ F) (h : Ready F C)
    (hR : Low F R) (ht : Feasible μ H) :
    weight F C R * slack μ H R ≤ objective F μ H - ChebUnit.value F := by
  have hh := (ht.2.2.1 R hR.factor.irred.ne_zero).2
  have hn : 0 ≤ slack μ H R := by unfold slack; linarith
  have he : Tendsto (fun b => objective F μ H - b) (𝓝[<] (ChebUnit.value F))
      (𝓝 (objective F μ H - ChebUnit.value F)) :=
    (continuous_const.sub continuous_id).continuousWithinAt
  apply le_of_tendsto_of_tendsto tendsto_const_nhds he
  filter_upwards [self_mem_nhdsWithin,near hR] with b hb hg
  obtain ⟨B,hB⟩ := h.2 b hb
  have hw := (coefficient hF h.1 hR hB hg).2.2
  exact (mul_le_mul_of_nonneg_right hw hn).trans
    (ChebContact.single hB.mass ht hF hB.upper R)

theorem active (hF : Differentiable ℂ F) (hR : Low F R) (ht : Attains F μ H) :
    (∫ x : ℝ, log ‖Polynomial.aeval (x:ℂ) R‖ ∂μ) = -H * R.natDegree := by
  obtain ⟨C,h⟩ := ready hF
  have hp := (positive hF h hR).2
  have hh := slack_bound hF h hR ht.1
  rw [ht.2,sub_self] at hh
  have hi : slack μ H R ≤ 0 := le_of_mul_le_mul_left (by simpa only [mul_zero] using hh) hp
  unfold slack at hi
  exact le_antisymm (by linarith) (ht.1.2.2.1 R hR.factor.irred.ne_zero).2

#print axioms coefficient
#print axioms finite_budget
#print axioms slack_bound
#print axioms active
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
  have hw (R) (hR : R ∈ S) := coefficient hF h.1 (hs R hR) hB (hg R hR)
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
  exact ⟨C,h.1,fun _ => positive hF h,fun S hs => ⟨finite_budget hF h S hs,
    fun _ _ ht => total_slack hF h ht S hs⟩⟩

#print axioms total_slack
#print axioms estimates
end SweepExceptional

