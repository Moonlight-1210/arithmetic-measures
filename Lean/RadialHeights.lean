import HatField
import RadialRate

/-!
Joint height stability for all complex conjugates of a finite orbit.
The same constants apply to every admissible radial control. The Green
height and the usual logarithmic Weil height are both compared with the
allowance of the optimal probability on the interval.
-/
noncomputable section
open Real MeasureTheory TraceRoots TraceNormalize TraceEmbedding ChebUnit ChebStability
open SweepHeight SweepLimit RadialObjective RadialRate
open scoped Classical
namespace RadialHeights

variable {F : ℂ → ℂ} {R : P} {r C A B L δ t : ℝ}

lemma positive_control (hF : Differentiable ℂ F) : ∃ C : ℝ, 0 < C ∧ Control F C := by
  obtain ⟨C,hC,hc⟩ := control hF
  refine ⟨C+1,by positivity,by positivity,?_⟩
  intro R hR r hr hr1
  exact (hc R hR r hr hr1).trans (add_le_add le_rfl
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right zero_le_one) (sqrt_nonneg _))))

lemma repair_cost (hR : Factor R) (hC : 0 ≤ C) :
    0 ≤ RadialRepair.cost (scale R) R ∧
    RadialRepair.cost (scale R) R ≤ budget C R := by
  have hr := RadialRate.pos hR
  have hr1 := RadialRate.lt hR
  constructor
  · unfold RadialRepair.cost
    apply sub_nonneg.mpr
    refine le_trans (log_nonpos hr.le hr1.le) (div_nonneg ?_ (Nat.cast_nonneg _))
    linarith [log_nonneg (show (1:ℝ) ≤ 4 by norm_num),
      log_nonpos (sub_nonneg.mpr hr1.le) (sub_le_self 1 hr.le)]
  exact (le_add_of_nonneg_right (mul_nonneg hC (sqrt_nonneg _))).trans
    (RadialScale.budget hR hC)

lemma height_diff (hR : Factor R) (hB : 0 < B)
    (he : energy (row (scale R) R) + 2*allowance (scale R) R ≤ B/t) :
    |SweepMetric.W R - H R| ≤ 2*sqrt (8*B) / sqrt t := by
  have hs := (RadialEnergy.gain hR (RadialRate.pos hR) (RadialRate.lt hR)).trans he
  have hl : loss R ^ 2 ≤ (8*B)/t := by
    rw [mul_div_assoc]
    linarith [(ChebPair.discr hR).1]
  have hh := sqrt_le_sqrt hl
  rw [sqrt_sq (loss_nonneg _),sqrt_div (by positivity)] at hh
  obtain ⟨hp,hu⟩ := SweepMetric.compare R
  rw [abs_sub_comm,abs_of_nonneg hp,mul_div_assoc]
  exact hu.trans (mul_le_mul_of_nonneg_left hh (by norm_num))

lemma allowance_diff {μ ν : Measure ℝ} {K J : ℝ}
    (hF : Differentiable ℂ F) (ht : Feasible μ K) (hμ : Attains F ν J)
    (hδ : 0 < δ) (hu : objective F μ K ≤ value F + δ)
    (hm : |(∫ x, field F x ∂μ) - ∫ x, field F x ∂ν| ≤ A) :
    |K-J| ≤ δ + A := by
  have hl := lower hF ht
  rw [← hμ.2] at hl hu
  unfold objective at hl hu
  obtain ⟨hh,hk⟩ := abs_le.mp hm
  apply abs_le.mpr
  constructor <;> linarith

theorem uniform (hF : Differentiable ℂ F) :
    ∃ A δ₀ : ℝ, 0 < A ∧ 0 < δ₀ ∧
    ∀ C : ℝ, Control F C → ∀ R : P, Factor R →
    ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ → score F R + budget C R ≤ value F + δ →
      0 < log (log (1/δ)) ∧ ∀ (μ : Measure ℝ) (J : ℝ), Attains F μ J →
      |H R-J| ≤ δ + budget C R + A / sqrt (log (log (1/δ))) ∧
      |SweepMetric.W R-J| ≤ δ + budget C R + A / sqrt (log (log (1/δ))) := by
  obtain ⟨L,hL,hf⟩ := HatField.bound hF
  obtain ⟨A,δ₁,hA,h₁,hp⟩ := ChebUnit.pair_bound hF
  obtain ⟨B,δ₂,hB,h₂,hq⟩ := ChebUnit.quantitative hF
  refine ⟨L*sqrt A + 2*sqrt (8*B),min δ₁ δ₂,by positivity,lt_min h₁ h₂,?_⟩
  intro C hc R hR δ hδ hs he
  obtain ⟨ht,hu⟩ := RadialRate.approx hc hR
  have hv := hu.trans he
  obtain ⟨hl,hq'⟩ := hq δ hδ (le_min_iff.mp hs).2
  have hd := height_diff hR hB (hq' _ _ ht hv).2
  refine ⟨hl,?_⟩
  intro μ J hμ
  have hg := hp δ hδ (le_min_iff.mp hs).1 _ _ _ _ ht hμ.1 hv
    (hμ.2.le.trans (le_add_of_nonneg_right hδ.le))
  have hm := (hf _ _ _ _ ht hμ.1).trans (mul_le_mul_of_nonneg_left (sqrt_le_sqrt hg) hL)
  rw [sqrt_div hA.le,← mul_div_assoc] at hm
  have ha := allowance_diff hF ht hμ hδ hv hm
  obtain ⟨hc₁,hc₂⟩ := repair_cost hR hc.1
  have hh : |H R - J| ≤ budget C R + (δ + L*sqrt A / sqrt (log (log (1/δ)))) := by
    apply (abs_sub_le _ (allowance (scale R) R) _).trans
    apply add_le_add _ ha
    rw [allowance,sub_add_eq_sub_sub,sub_self,zero_sub,abs_neg,abs_of_nonneg hc₁]
    exact hc₂
  have hn : 0 ≤ 2*sqrt (8*B) / sqrt (log (log (1/δ))) := by positivity
  rw [add_div]
  constructor
  · linarith
  exact (abs_sub_le _ (H R) _).trans ((add_le_add hd hh).trans (by linarith))

theorem bound (hF : Differentiable ℂ F) :
    ∃ C A δ₀ : ℝ, 0 < C ∧ 0 < A ∧ 0 < δ₀ ∧
    ∀ R : P, Factor R → ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
      score F R + budget C R ≤ value F + δ → 0 < log (log (1/δ)) ∧
      ∀ (μ : Measure ℝ) (J : ℝ), Attains F μ J →
      |H R-J| ≤ δ + budget C R + A / sqrt (log (log (1/δ))) ∧
      |SweepMetric.W R-J| ≤ δ + budget C R + A / sqrt (log (log (1/δ))) := by
  obtain ⟨C,hC,hc⟩ := positive_control hF
  obtain ⟨A,δ₀,hA,h₀,h⟩ := uniform hF
  exact ⟨C,A,δ₀,hC,hA,h₀,h C hc⟩

#print axioms positive_control
#print axioms height_diff
#print axioms RadialHeights.uniform
#print axioms RadialHeights.bound
end RadialHeights
