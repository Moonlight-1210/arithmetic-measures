import SweepBase
import SweepMix

/-!
The one-point clipped comparison implies a comparison for the product
of two swept probabilities. A weaker clipped inequality applies even at
coincident points and is used inside the iterated integral.
-/

noncomputable section
open MeasureTheory Real SweepBase ChebUnit
namespace SweepDouble

def clip (n : ℕ) (p : ℝ × ℝ) := log (max (exp (-(n:ℝ))) |p.1-p.2|)

lemma continuous_clip (n : ℕ) : Continuous (clip n) :=
  (continuous_const.max (continuous_fst.sub continuous_snd).abs).log
    fun _ => (lt_max_of_lt_left (exp_pos _)).ne'

lemma continuous_cut (w : ℂ) (n : ℕ) :
    Continuous (fun x : ℝ => log (max (exp (-(n:ℝ))) ‖(x:ℂ)-w‖)) :=
  (continuous_const.max (Complex.continuous_ofReal.sub continuous_const).norm).log
    fun _ => (lt_max_of_lt_left (exp_pos _)).ne'

variable {β : ℂ → Measure ℝ}
  (hβ : ∀ z, IsProbabilityMeasure (β z)) (hI : ∀ z, (β z).support ⊆ I)
  (ht : ∀ {z w : ℂ}, z ≠ w → ∀ n : ℕ, log ‖z-w‖ - G z + defect z*defect w/8 ≤
    ∫ x : ℝ, log (max (exp (-(n:ℝ))) ‖(x:ℂ)-w‖) ∂β z)

include hβ hI in
theorem self (z : ℂ) (n : ℕ) :
    -(n:ℝ) ≤ ∫ p, clip n p ∂(β z).prod (β z) := by
  have hi := SweepMix.prod_int (hI z) (hI z) (continuous_clip n)
  have he : (∫ _ : ℝ × ℝ, log (exp (-(n:ℝ))) ∂(β z).prod (β z)) = -(n:ℝ) := by
    rw [integral_const,probReal_univ,one_smul,log_exp]
  exact he.symm.le.trans (integral_mono (integrable_const _) hi
    fun p => log_le_log (exp_pos _) (le_max_left _ _))

include hβ hI ht in
lemma weak (z w : ℂ) (n : ℕ) :
    log (max (exp (-(n:ℝ))) ‖z-w‖) - G z ≤
      ∫ x : ℝ, log (max (exp (-(n:ℝ))) ‖(x:ℂ)-w‖) ∂β z := by
  rcases le_total (exp (-(n:ℝ))) ‖z-w‖ with h|h
  · have hn := sub_ne_zero.mp (norm_pos_iff.mp ((exp_pos _).trans_le h))
    rw [max_eq_right h]
    exact (le_add_of_nonneg_right (div_nonneg
      (mul_nonneg (defect_nonneg z) (defect_nonneg w)) (by norm_num))).trans (ht hn n)
  rw [max_eq_left h]
  have hi := SweepMix.cont_int (hI z) (continuous_cut w n)
  have he : (∫ _ : ℝ, log (exp (-(n:ℝ))) ∂β z) = log (exp (-(n:ℝ))) := by
    rw [integral_const,probReal_univ,one_smul]
  exact (sub_le_self _ (G_nonneg z)).trans (he.symm.le.trans
    (integral_mono (integrable_const _) hi fun x => log_le_log (exp_pos _) (le_max_left _ _)))

include hβ hI ht in
theorem pair {z w : ℂ} (h : z ≠ w) (n : ℕ) :
    log ‖z-w‖ - G z - G w + defect z*defect w/8 ≤
      ∫ p, clip n p ∂(β z).prod (β w) := by
  have hi := SweepMix.prod_int (hI z) (hI w) (continuous_clip n)
  have hj := SweepMix.cont_int (hI z) (continuous_cut w n)
  have hl (x : ℝ) : log (max (exp (-(n:ℝ))) ‖(x:ℂ)-w‖) - G w ≤
      ∫ y, clip n (x,y) ∂β w := by
    have hv := weak hβ hI ht w x n
    rw [norm_sub_rev w] at hv
    apply hv.trans_eq
    apply integral_congr_ae
    refine Filter.Eventually.of_forall fun y => ?_
    dsimp only [clip]
    rw [norm_sub_rev (y:ℂ),← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  have hv := integral_mono (hj.sub (integrable_const (G w))) hi.integral_prod_left hl
  simp only [Pi.sub_apply] at hv
  rw [integral_sub hj (integrable_const _),integral_const,probReal_univ,one_smul] at hv
  rw [integral_prod _ hi]
  linarith [ht h n]

#print axioms continuous_clip
#print axioms self
#print axioms weak
#print axioms pair

end SweepDouble
