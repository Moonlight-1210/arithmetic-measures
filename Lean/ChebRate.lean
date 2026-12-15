import ChebRigidity
import ChebModulus

/-! Stability at the weighted integer Chebyshev minimum on the unit interval.
The constants and the range of validity are uniform over feasible pairs. -/
noncomputable section
open Real MeasureTheory Filter TraceEmbedding TraceUniqueness ChebStability
open scoped Classical
namespace ChebUnit

variable {μ ν : Measure ℝ} {F : ℂ → ℂ} {H J : ℝ}

lemma allowances (hF : Differentiable ℂ F) :
    ∃ U : ℝ, ∀ (μ : Measure ℝ) (H : ℝ), Feasible μ H →
      objective F μ H ≤ value F + 1 → H ≤ U := by
  obtain ⟨x,_,hx⟩ := isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr zero_le_one)
    (continuous_field hF).continuousOn
  refine ⟨value F + 1 - field F x,?_⟩
  intro μ H ht hv
  have := ht.2.1
  have hl := integral_mono_ae (integrable_const (field F x))
    (ht.integrable hF) (ht.ae.mono (fun _ h => hx h))
  rw [integral_const,probReal_univ,one_smul] at hl
  unfold objective at hv
  linarith

/-- The logarithmic energy has the sign convention I = ∬ log |x-y|. -/
theorem quantitative (hF : Differentiable ℂ F) :
    ∃ A δ₀ : ℝ, 0 < A ∧ 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
      0 < log (log (1/δ)) ∧
      ∀ (μ : Measure ℝ) (H : ℝ), Feasible μ H → objective F μ H ≤ value F + δ →
        0 ≤ energy μ + 2*H ∧ energy μ + 2*H ≤ A / log (log (1/δ)) := by
  obtain ⟨C,hC,he⟩ := extension hF
  obtain ⟨M,hw⟩ := sharp hF he
  obtain ⟨U,hU⟩ := allowances hF
  obtain ⟨K,hK,hB⟩ := exists_barrier zero_lt_one hF M U
  refine ⟨_,_,ChebModulus.bound_pos hK.le hC,ChebModulus.threshold_pos K C,?_⟩
  intro δ hδ hs
  refine ⟨ChebModulus.loglog_pos hδ hs,?_⟩
  intro μ H ht hnear
  have := ht.2.1
  have hh := hU μ H ht (hnear.trans (add_le_add_right
    (hs.trans (ChebModulus.threshold_le_one K C)) _))
  have hE := (ChebGood.good zero_lt_one ht.ae ht.positive.le hh ht.2).2.2.2.1
  refine ⟨hE,ChebModulus.rate hK.le hC hE hδ hs ?_⟩
  intro s hs₀ hc n hn h
  exact rate zero_lt_one hF hB hK hw hC ht.ae ht.positive.le hh ht.2 hs₀ hc n hn
    (hnear.trans (add_le_add_right h _))

/-- The two allowances need not coincide. -/
theorem pair_bound (hF : Differentiable ℂ F) :
    ∃ A δ₀ : ℝ, 0 < A ∧ 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
      ∀ (μ ν : Measure ℝ) (H J : ℝ), Feasible μ H → Feasible ν J →
      objective F μ H ≤ value F + δ → objective F ν J ≤ value F + δ →
      LogKernel.gap (emb μ) (emb ν) ≤ A / log (log (1/δ)) := by
  obtain ⟨A,δ₀,hA,h₀,h⟩ := quantitative hF
  refine ⟨4*A,δ₀,by positivity,h₀,?_⟩
  intro δ hδ hs μ ν H J ht hu hm hn
  have hv := midpoint_objective hF ht hu
  have hl := (ChebMidpoint.pair zero_lt_one ht.1 hu.1 ht.positive.le hu.positive.le
    ht.2 hu.2).2.2.1
  apply hl.trans
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left ((h δ hδ hs).2 _ _ (ht.midpoint hu) (by linarith)).2
    (by norm_num)

#print axioms allowances
#print axioms quantitative
#print axioms pair_bound
end ChebUnit
end
