import LocalExpose

/-!
Testing a probability only against polynomial external fields recovers
all continuous majorants of the logarithmic constraints. In particular
this includes every lower truncation, even at atoms on algebraic roots.
-/
noncomputable section
open Real MeasureTheory Polynomial TraceRoots TraceNormalize ChebUnit
namespace LocalDualTest

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {H : ℝ} {p : P}

theorem majorant (hs : μ.support ⊆ I)
    (h : ∀ Q : ℝ[X], value (fun z : ℂ => aeval z Q) ≤ H + ∫ x : ℝ, Q.eval x ∂μ)
    (hp : Factor p) {f : ℝ → ℝ} (hf : ContinuousOn f I)
    (hu : ∀ x ∈ I, ‖aeval (x:ℂ) p‖ ≤ exp (f x)) :
    -H * (p.natDegree:ℝ) ≤ ∫ x : ℝ, f x ∂μ := by
  let g (x : ℝ) := f x / p.natDegree
  have hg : ContinuousOn g I := hf.div_const _
  have hm : ∀ᵐ x ∂μ, x ∈ I := Filter.mem_of_superset Measure.support_mem_ae hs
  have hi : Integrable g μ := by
    have hi' := hg.integrableOn_compact (μ:=μ) isCompact_Icc
    rwa [IntegrableOn,Measure.restrict_eq_self_of_ae_mem hm] at hi'
  have hd := ChebOrbit.pos hp
  rw [← le_div_iff₀ hd,← integral_div]
  change -H ≤ ∫ x, g x ∂μ
  by_contra! hlt
  let ε := (-H - ∫ x, g x ∂μ)/3
  have hε : 0 < ε := by unfold ε; linarith
  obtain ⟨Q,hQ⟩ := exists_polynomial_near_of_continuousOn 0 1 g hg ε hε
  have hv : -ε ≤ value (fun z : ℂ => aeval z Q) := by
    apply LocalBump.threshold Q.differentiable_aeval hp
    intro x hx
    apply (hu x hx).trans
    rw [exp_le_exp,LocalExpose.real_eval,← div_le_iff₀ hd]
    change g x ≤ Q.eval x - -ε
    linarith [(abs_lt.mp (hQ x hx)).1]
  have hl : (fun x => Q.eval x) ≤ᵐ[μ] (fun x => g x + ε) := by
    filter_upwards [hm] with x hx
    linarith [(abs_lt.mp (hQ x hx)).2]
  have hb := integral_mono_ae (SweepMix.cont_int hs Q.continuous)
    (hi.add (integrable_const ε)) hl
  simp only [Pi.add_apply] at hb
  rw [integral_add hi (integrable_const _),integral_const,probReal_univ,one_smul] at hb
  unfold ε at hb hv
  linarith [h Q]

theorem bound (hs : μ.support ⊆ I)
    (h : ∀ Q : ℝ[X], value (fun z : ℂ => aeval z Q) ≤ H + ∫ x : ℝ, Q.eval x ∂μ)
    (hp : Factor p) (n : ℕ) :
    -H * (p.natDegree:ℝ) ≤
      ∫ x : ℝ, log (max (exp (-(n:ℝ))) ‖aeval (x:ℂ) p‖) ∂μ := by
  have hv (x : ℝ) : 0 < max (exp (-(n:ℝ))) ‖aeval (x:ℂ) p‖ :=
    lt_max_of_lt_left (exp_pos _)
  apply majorant hs h hp
  · exact (continuous_const.max
      (p.continuous_aeval.comp Complex.continuous_ofReal).norm).continuousOn.log
        (fun x _ => (hv x).ne')
  intro x _
  rw [exp_log (hv x)]
  exact le_max_right _ _

#print axioms majorant
#print axioms bound
end LocalDualTest

