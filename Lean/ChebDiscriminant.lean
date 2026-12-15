import ChebLimit
import ChebPair

/-! Normalized discriminants and resultants for nonsingular conjugate
arrays in the weighted problem. Repeated polynomials across the two
arrays are allowed in the pair statistic. -/
noncomputable section
open Real Filter MeasureTheory TraceNormalize TraceRoots TraceEmbedding
open SmithEnergy TraceRepulsion
open scoped Classical Topology
namespace ChebUnit

variable {F : ℂ → ℂ} {R S : ℕ → P}

def pairCost (p q : P) := pair p q + height p + height q

lemma pair_nonneg {p q : P} (hp : Factor p) (hq : Factor q) : 0 ≤ pairCost p q := by
  by_cases he : p = q
  · subst q
    obtain ⟨hl,hu⟩ := ChebPair.discr hp
    unfold pairCost height
    linarith
  obtain ⟨hl,hu⟩ := ChebPair.resultant hp hq he
  exact hl.trans_eq hu

/-- Both sequences may coincide. A zero distance contributes zero to
the pair sum, as in the off-diagonal discriminant formula. -/
theorem pairs (hF : Differentiable ℂ F)
    (hR : ∀ n, Factor (R n)) (hallR : ∀ n, InUnit (R n)) (hr : Function.Injective R)
    (htR : Tendsto (fun n => orbitValue F (R n)) atTop (𝓝 (value F)))
    (hS : ∀ n, Factor (S n)) (hallS : ∀ n, InUnit (S n)) (hs : Function.Injective S)
    (htS : Tendsto (fun n => orbitValue F (S n)) atTop (𝓝 (value F))) :
    Tendsto (fun n => pairCost (R n) (S n)) atTop (𝓝 0) := by
  obtain ⟨μ,H,hμ⟩ := attaining_probability hF
  obtain ⟨hd,hi,_⟩ := ChebEnergy.log_energy_bound hμ.1.positive.le hμ.1.2
  have he := zero hF hμ.1 hμ.2.le
  obtain ⟨hwR,hhR,haR⟩ := conjugates hF hμ hR hallR hr htR
  obtain ⟨hwS,hhS,haS⟩ := conjugates hF hμ hS hallS hs htS
  have ha : Integrable a (μ : Measure ℝ) := by
    have hj : IntegrableOn a I (μ : Measure ℝ) :=
      cont_a.continuousOn.integrableOn_compact isCompact_Icc
    rwa [IntegrableOn,Measure.restrict_eq_self_of_ae_mem hμ.1.ae] at hj
  refine tendsto_order.mpr ⟨fun b hb => Eventually.of_forall
    (fun n => hb.trans_le (pair_nonneg (hR n) (hS n))),?_⟩
  intro b hb
  have h₁ := ChebPair.upper hR hS hallR hallS hwR hwS (haR a cont_a) (haS a cont_a) ha hi
    (b:=b/2-2*H) (by linarith)
  have h₂ := (hhR.add hhS).eventually (gt_mem_nhds (show H+H < b/2+2*H by linarith))
  filter_upwards [h₁,h₂] with n hn hn'
  change height (R n) + height (S n) < _ at hn'
  unfold pairCost
  linarith

theorem discriminants (hF : Differentiable ℂ F)
    (hR : ∀ n, Factor (R n)) (hall : ∀ n, InUnit (R n)) (hr : Function.Injective R)
    (ht : Tendsto (fun n => orbitValue F (R n)) atTop (𝓝 (value F))) :
    Tendsto (fun n => log |((R n).discr : ℝ)| / ((R n).natDegree:ℝ)^2)
      atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (pairs hF hR hall hr ht hR hall hr ht) (fun n => (ChebPair.discr (hR n)).1) ?_
  intro n
  unfold pairCost height
  linarith [(ChebPair.discr (hR n)).2]

theorem resultants (hF : Differentiable ℂ F)
    (hR : ∀ n, Factor (R n)) (hallR : ∀ n, InUnit (R n)) (hr : Function.Injective R)
    (htR : Tendsto (fun n => orbitValue F (R n)) atTop (𝓝 (value F)))
    (hS : ∀ n, Factor (S n)) (hallS : ∀ n, InUnit (S n)) (hs : Function.Injective S)
    (htS : Tendsto (fun n => orbitValue F (S n)) atTop (𝓝 (value F)))
    (hne : ∀ᶠ n in atTop, R n ≠ S n) :
    Tendsto (fun n => log |((Polynomial.resultant (R n) (S n) (R n).natDegree
        (S n).natDegree : ℤ) : ℝ)| / (((R n).natDegree:ℝ) * (S n).natDegree))
      atTop (𝓝 0) := by
  exact (pairs hF hR hallR hr htR hS hallS hs htS).congr'
    (hne.mono fun n hn => (ChebPair.resultant (hR n) (hS n) hn).2.symm)

#print axioms pairs
#print axioms discriminants
#print axioms resultants
end ChebUnit
end
