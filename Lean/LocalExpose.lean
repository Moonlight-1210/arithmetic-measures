import LocalBump
import Mathlib.Topology.ContinuousMap.Weierstrass
import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-!
A polynomial field exposes any strict shortfall in a continuous
integer-polynomial test. The test need not coincide with the orbit.
-/

noncomputable section
open Real MeasureTheory Polynomial TraceRoots TraceNormalize ChebUnit ChebStability
open SweepLimit SweepExceptional SweepHeight
namespace LocalExpose

variable {p q : P}

lemma real_eval (Q : ℝ[X]) (x : ℝ) :
    field (fun z : ℂ => aeval z Q) x = Q.eval x := by
  have he : aeval (x:ℂ) Q = ((Q.eval x : ℝ) : ℂ) :=
    @aeval_algebraMap_apply_eq_algebraMap_eval ℝ ℂ _ _ _ x Q
  rw [field,he,Complex.ofReal_re]

lemma approx (hq : Factor q) (ha : ∀ x ∈ I, aeval (x:ℂ) q ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ Q : ℝ[X], -ε ≤ value (fun z : ℂ => aeval z Q) ∧
      ∀ x ∈ I, field (fun z : ℂ => aeval z Q) x ≤ log ‖aeval (x:ℂ) q‖ / q.natDegree + ε := by
  have hlog : ContinuousOn (fun x : ℝ => log ‖aeval (x:ℂ) q‖) I :=
    (q.continuous_aeval.comp Complex.continuous_ofReal).norm.continuousOn.log
      (fun x hx => norm_ne_zero_iff.mpr (ha x hx))
  obtain ⟨Q,hQ⟩ := exists_polynomial_near_of_continuousOn 0 1 _
    (hlog.div_const (q.natDegree:ℝ)) ε hε
  refine ⟨Q,LocalBump.threshold Q.differentiable_aeval hq ?_,?_⟩
  · intro x hx
    rw [real_eval,← log_le_iff_le_exp (norm_pos_iff.mpr (ha x hx)),← div_le_iff₀ (ChebOrbit.pos hq)]
    linarith [(abs_lt.mp (hQ x hx)).1]
  intro x hx
  rw [real_eval]
  linarith [(abs_lt.mp (hQ x hx)).2]

theorem test (hp : Factor p) (hq : Factor q) (ha : ∀ x ∈ I, aeval (x:ℂ) q ≠ 0)
    (T : ℝ) (hT : T < -(∫ x : ℝ, log ‖aeval (x:ℂ) q‖ ∂SweepMix.mix p SweepDisk.β) /
      q.natDegree - H p) :
    ∃ Q : ℝ[X], T < deficit (fun z : ℂ => aeval z Q) p := by
  let μ := SweepMix.mix p SweepDisk.β
  have hμ : IsProbabilityMeasure μ := SweepMix.probability hp SweepDisk.probability
  have hs : μ.support ⊆ I := SweepMix.support hp SweepDisk.support
  have hm : ∀ᵐ x ∂μ, x ∈ I := Filter.mem_of_superset Measure.support_mem_ae hs
  let f (x : ℝ) := log ‖aeval (x:ℂ) q‖ / q.natDegree
  have hf : ContinuousOn f I := by
    have hlog : ContinuousOn (fun x : ℝ => log ‖aeval (x:ℂ) q‖) I :=
      (q.continuous_aeval.comp Complex.continuous_ofReal).norm.continuousOn.log
        (fun x hx => norm_ne_zero_iff.mpr (ha x hx))
    exact hlog.div_const _
  have hi : Integrable f μ := by
    have h := hf.integrableOn_compact (μ:=μ) isCompact_Icc
    rwa [IntegrableOn,Measure.restrict_eq_self_of_ae_mem hm] at h
  let ε := (-(∫ x, f x ∂μ) - H p - T)/3
  have hε : 0 < ε := by
    unfold ε f μ
    rw [integral_div,← neg_div]
    linarith
  obtain ⟨Q,hQ,hu⟩ := approx hq ha hε
  let F (z : ℂ) := aeval z Q
  have hF : Differentiable ℂ F := Q.differentiable_aeval
  have hv : (fun x => field F x) ≤ᵐ[μ] (fun x => f x + ε) := hm.mono hu
  have hb := integral_mono_ae (SweepMix.cont_int hs (continuous_field hF))
    (hi.add (integrable_const ε)) hv
  simp only [Pi.add_apply] at hb
  rw [integral_add hi (integrable_const _),integral_const,probReal_univ,one_smul] at hb
  refine ⟨Q,?_⟩
  change T < value F - ((∫ x, field F x ∂μ) + H p)
  change -ε ≤ value F at hQ
  unfold ε at hε hQ hb
  linarith

theorem poly (hp : Factor p) (ha : ∀ x ∈ I, aeval (x:ℂ) p ≠ 0)
    (T : ℝ) (hT : T < -(∫ x : ℝ, log ‖aeval (x:ℂ) p‖ ∂SweepMix.mix p SweepDisk.β) /
      p.natDegree - H p) :
    ∃ Q : ℝ[X], T < deficit (fun z : ℂ => aeval z Q) p :=
  test hp hp ha T hT

theorem lower (hp : Factor p) (ha : ∀ x ∈ I, aeval (x:ℂ) p ≠ 0)
    (T : ℝ) (hT : T < -(∫ x : ℝ, log ‖aeval (x:ℂ) p‖ ∂SweepMix.mix p SweepDisk.β) /
      p.natDegree - H p) :
    ∃ F : ℂ → ℂ, Differentiable ℂ F ∧ T < deficit F p := by
  obtain ⟨Q,hQ⟩ := poly hp ha T hT
  exact ⟨_,Q.differentiable_aeval,hQ⟩

#print axioms approx
#print axioms test
#print axioms poly
#print axioms lower
end LocalExpose

