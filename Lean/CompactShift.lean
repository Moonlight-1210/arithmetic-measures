import CompactLog

/-! A constant defect in a logarithmic test. -/
noncomputable section
open MeasureTheory Real Filter
open scoped Classical
namespace CompactLog
variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [Nonempty X]
variable [MeasurableSpace X] [OpensMeasurableSpace X]
variable {μ : Measure X} [IsProbabilityMeasure μ]

theorem shifted {g : X → ℝ} (hg : Continuous g) (hn : ∀ x, 0 ≤ g x)
    (B : ℝ) (h : ∀ n : ℕ,
      0 ≤ ∫ x, log (max (exp (-(n:ℝ) - B)) (g x)) + B ∂μ) :
    (∀ᵐ x ∂μ, 0 < g x) ∧ Integrable (fun x => log (g x)) μ ∧
      -B ≤ ∫ x, log (g x) ∂μ := by
  have hE := exp_pos B
  let k := fun x => exp B * g x
  have hk : Continuous k := continuous_const.mul hg
  have he (n : ℕ) : 0 ≤ ∫ x, clip k n x ∂μ := by
    refine (h n).trans_eq (integral_congr_ae (Eventually.of_forall fun x => ?_))
    have ha : 0 < max (exp (-(n:ℝ) - B)) (g x) := lt_max_of_lt_left (exp_pos _)
    have hi : exp B * exp (-(n:ℝ) - B) = exp (-(n:ℝ)) := by
      rw [← exp_add]; congr 1; ring
    have hj : exp B * max (exp (-(n:ℝ) - B)) (g x) =
        max (exp (-(n:ℝ))) (k x) := by
      rw [mul_max_of_nonneg _ _ hE.le,hi]
    rw [clip,← hj,log_mul hE.ne' ha.ne',log_exp,add_comm]
  obtain ⟨ha,hb,hc⟩ := remove hk (fun x => mul_nonneg hE.le (hn x)) he
  have hz : ∀ᵐ x ∂μ, 0 < g x := by
    filter_upwards [ha] with x hx
    exact pos_of_mul_pos_right hx hE.le
  have heq : (fun x => log (k x) - B) =ᵐ[μ] fun x => log (g x) := by
    filter_upwards [hz] with x hx
    dsimp only [k]
    rw [log_mul hE.ne' hx.ne',log_exp]
    ring
  refine ⟨hz,(hb.sub (integrable_const B)).congr heq, ?_⟩
  rw [← integral_congr_ae heq,integral_sub hb (integrable_const B),
    integral_const,probReal_univ,one_smul]
  linarith

#print axioms shifted
end CompactLog
