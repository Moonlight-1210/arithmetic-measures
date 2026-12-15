import LocalExpose

/-!
Rational polynomial fields suffice for the dual inequalities on the
unit interval. Both terms in the inequality are 1-Lipschitz for the
uniform norm of the real field on the interval.
-/

noncomputable section
open Real Polynomial MeasureTheory ChebUnit ChebStability

namespace LocalRational

lemma approx (P : ℝ[X]) {ε : ℝ} (hε : 0 < ε) :
    ∃ Q : ℚ[X], ∀ x ∈ I, |P.eval x - aeval x Q| ≤ ε := by
  induction P using Polynomial.induction_on' generalizing ε with
  | add P Q hP hQ =>
    obtain ⟨A,ha⟩ := hP (half_pos hε)
    obtain ⟨B,hb⟩ := hQ (half_pos hε)
    refine ⟨A + B,fun x hx => ?_⟩
    rw [eval_add,map_add,add_sub_add_comm]
    exact (abs_add_le _ _).trans ((add_le_add (ha x hx) (hb x hx)).trans_eq (add_halves ε))
  | monomial n a =>
    obtain ⟨q,hq,hq'⟩ := exists_rat_btwn (show a < a + ε by linarith)
    refine ⟨C q * X^n,fun x hx => ?_⟩
    rw [← C_mul_X_pow_eq_monomial,eval_mul,eval_C,eval_pow,eval_X,
      map_mul,aeval_C,map_pow,aeval_X,← sub_mul,abs_mul]
    have hq'' : |a - algebraMap ℚ ℝ q| ≤ ε := by
      change |a - (q : ℝ)| ≤ ε
      rw [abs_of_nonpos (by linarith)]
      linarith
    have hpow : |x ^ n| ≤ 1 := by
      rw [abs_of_nonneg (pow_nonneg hx.1 n)]
      exact pow_le_one₀ hx.1 hx.2
    exact (mul_le_of_le_one_right (abs_nonneg _) hpow).trans hq''

lemma integral_le {μ : Measure ℝ} [IsProbabilityMeasure μ] (hs : μ.support ⊆ I)
    {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) {ε : ℝ}
    (h : ∀ x ∈ I, f x ≤ g x + ε) :
    (∫ x, f x ∂μ) ≤ (∫ x, g x ∂μ) + ε := by
  have hm : ∀ᵐ x ∂μ, x ∈ I := Filter.mem_of_superset Measure.support_mem_ae hs
  have hi := SweepMix.cont_int hs hf
  have hj := SweepMix.cont_int hs hg
  have ht : (∫ x, f x ∂μ) ≤ ∫ x, g x + ε ∂μ :=
    integral_mono_ae hi (hj.add (integrable_const ε)) (hm.mono h)
  rwa [integral_add hj (integrable_const _),integral_const,probReal_univ,one_smul] at ht

lemma compare {F G : ℂ → ℂ} (hf : Differentiable ℂ F) (hg : Differentiable ℂ G)
    {ε : ℝ} (h : ∀ x ∈ I, field F x ≤ field G x + ε) : value F ≤ value G + ε := by
  obtain ⟨ν,J,hν,hj⟩ := (ChebUnit.minimum hg).2
  have := hν.2.1
  have hi := integral_le hν.1 (continuous_field hf) (continuous_field hg) h
  have hl := ChebUnit.lower hf hν
  unfold objective at hj hl
  linarith

theorem real {μ : Measure ℝ} [IsProbabilityMeasure μ] (hs : μ.support ⊆ I) {H : ℝ}
    (h : ∀ Q : ℚ[X], value (fun z : ℂ => aeval z Q) ≤ H + ∫ x : ℝ, aeval x Q ∂μ) :
    ∀ P : ℝ[X], value (fun z : ℂ => aeval z P) ≤ H + ∫ x : ℝ, P.eval x ∂μ := by
  intro P
  by_contra! hlt
  let ε := (value (fun z : ℂ => aeval z P) - (H + ∫ x : ℝ, P.eval x ∂μ))/3
  have hp : 0 < ε := by unfold ε; linarith
  obtain ⟨Q,hQ⟩ := approx P hp
  let A := Q.map (algebraMap ℚ ℝ)
  have hq : value (fun z : ℂ => aeval z A) ≤ H + ∫ x : ℝ, A.eval x ∂μ := by
    unfold A
    simp_rw [aeval_map_algebraMap,eval_map_algebraMap]
    exact h Q
  have ht (x : ℝ) (hx : x ∈ I) : |P.eval x - A.eval x| ≤ ε := by
    rw [show A.eval x = aeval x Q from eval_map_algebraMap Q x]
    exact hQ x hx
  have hu : value (fun z : ℂ => aeval z P) ≤ value (fun z : ℂ => aeval z A) + ε := by
    apply compare P.differentiable_aeval A.differentiable_aeval
    intro x hx
    rw [LocalExpose.real_eval,LocalExpose.real_eval]
    linarith [(abs_le.mp (ht x hx)).2]
  have hv := integral_le hs A.continuous P.continuous (ε := ε)
    (fun x hx => by linarith [(abs_le.mp (ht x hx)).1])
  unfold ε at hu hv
  linarith

#print axioms approx
#print axioms integral_le
#print axioms compare
#print axioms real

end LocalRational
