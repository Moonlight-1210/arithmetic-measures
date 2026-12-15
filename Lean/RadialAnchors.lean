import RadialUnit
import SweepClassical
import ChebLow

/-!
Below the unweighted Green height threshold, sufficiently large
discriminant and defect rebates force three simultaneous unit relations.
-/
noncomputable section
open Real Polynomial TraceRoots TraceNormalize ChebUnit ChebStability
open SweepHeight SweepLimit RadialRefund
namespace RadialAnchors

variable {p R : P}

lemma low {F : ℂ → ℂ} (hp : ChebExceptional.Low F p) : SweepExceptional.Low F p := by
  refine ⟨hp.factor,?_⟩
  rw [SweepExceptional.deficit, SweepClassical.score_eq F hp.factor hp.inside]
  exact hp.pos

lemma control : RadialControl.Strong (fun _ => 0) 0 := by
  refine ⟨le_rfl,?_⟩
  intro R _ r _ _
  simp [SweepClassical.score_zero,objective,field]

lemma eval_eq (R : P) (a : ℤ) : |resultant R (X-C a) R.natDegree 1| = |R.eval a| := by
  rw [resultant_X_sub_C_right _ _ a le_rfl,abs_mul,abs_pow]
  simp

theorem threshold (hp : ChebExceptional.Low (fun _ => 0) p) :
    ∃ B : ℝ, 0 < B ∧ ∀ R : P, Factor R → p.natDegree < R.natDegree →
      H R ≤ ChebValue.value I →
      (R.natDegree:ℝ) * exp (-(R.natDegree:ℝ)*rebate R/2) < B →
      |resultant R p R.natDegree p.natDegree| = 1 := by
  have hF : Differentiable ℂ (fun _ : ℂ => (0:ℂ)) := differentiable_const _
  obtain ⟨K,hk⟩ := ChebExceptional.ready hF
  have hw := (SweepExceptional.positive hF hk (low hp)).2
  have hl := log_pos (show (1:ℝ) < 2 by norm_num)
  refine ⟨SweepExceptional.weight (fun _ => 0) K p * log 2 / 6,by positivity,?_⟩
  intro R hR hd hH hgap
  have hne : R ≠ p := fun e => hd.ne (congrArg natDegree e.symm)
  apply RadialUnit.unit hF control hk hR (low hp) hne
  · rwa [SweepClassical.score_zero,value_zero]
  rw [lt_div_iff₀ (by norm_num : (0:ℝ) < 6)] at hgap
  linarith

/-- The three unit constraints use one constant independent of R. -/
theorem anchors :
    ∃ B : ℝ, 0 < B ∧ ∀ R : P, Factor R → 1 < R.natDegree →
      H R ≤ ChebValue.value I →
      (R.natDegree:ℝ) * exp (-(R.natDegree:ℝ)*rebate R/2) < B →
      |R.eval 0| = 1 ∧ |R.eval 1| = 1 ∧ |resultant R (C 2*X-1) R.natDegree 1| = 1 := by
  obtain ⟨B₀,h₀,u₀⟩ := threshold ChebLow.zero
  obtain ⟨B₁,h₁,u₁⟩ := threshold ChebLow.one
  obtain ⟨B₂,h₂,u₂⟩ := threshold ChebLow.half
  refine ⟨min B₀ (min B₁ B₂),lt_min h₀ (lt_min h₁ h₂),?_⟩
  intro R hR hd hH hgap
  have hd₁ : (X-1 : P).natDegree = 1 := by simpa using natDegree_X_sub_C (1 : ℤ)
  have hd₂ : (C (2:ℤ)*X-1).natDegree = 1 := by
    rw [natDegree_sub_eq_left_of_natDegree_lt
      (by rw [natDegree_C_mul (by norm_num)]; simp),natDegree_C_mul (by norm_num),natDegree_X]
  rw [lt_min_iff,lt_min_iff] at hgap
  have hz := u₀ R hR (by rwa [natDegree_X]) hH hgap.1
  have ho := u₁ R hR (by rwa [hd₁]) hH hgap.2.1
  have ht := u₂ R hR (by rwa [hd₂]) hH hgap.2.2
  rw [← eval_eq R 0, ← eval_eq R 1, map_zero,sub_zero,map_one]
  exact ⟨by rwa [natDegree_X] at hz,by rwa [hd₁] at ho,by rwa [hd₂] at ht⟩

#print axioms RadialAnchors.threshold
#print axioms RadialAnchors.anchors
end RadialAnchors

