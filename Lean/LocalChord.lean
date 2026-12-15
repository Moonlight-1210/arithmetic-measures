import ChebOrbit
import Mathlib.Analysis.Normed.Field.Ultra

/-! Chordal distances to finite centers and infinity over an
ultrametric field. The diagonal of the log kernel is omitted. -/
noncomputable section
open Real
open scoped Classical
namespace LocalChord
variable {K : Type*} [NormedField K]

def m (z : K) := max 1 ‖z‖

lemma one (z : K) : 1 ≤ m z := le_max_left _ _
lemma norm_le (z : K) : ‖z‖ ≤ m z := le_max_right _ _
lemma pos (z : K) : 0 < m z := zero_lt_one.trans_le (one z)

def chord (z : K) : Option K → ℝ
  | none => 1 / m z
  | some a => ‖z-a‖ / (m z * m a)

def kernel (z w : K) : ℝ :=
  if z = w then 0 else log (m z) + log (m w) - log ‖z-w‖

lemma nonneg (z : K) (a : Option K) : 0 ≤ chord z a := by
  cases a with
  | none => exact div_nonneg zero_le_one (pos z).le
  | some a => exact div_nonneg (norm_nonneg _) (mul_pos (pos z) (pos a)).le

variable [IsUltrametricDist K]

lemma sub (z w : K) : ‖z-w‖ ≤ max ‖z‖ ‖w‖ := by
  simpa only [sub_eq_add_neg,norm_neg] using IsUltrametricDist.norm_add_le_max z (-w)

lemma le (z : K) (a : Option K) : chord z a ≤ 1 := by
  cases a with
  | none => exact (div_le_one (pos z)).mpr (one z)
  | some a =>
    apply (div_le_one (mul_pos (pos z) (pos a))).mpr
    exact (sub z a).trans (max_le ((norm_le z).trans (le_mul_of_one_le_right
      (pos z).le (one a))) ((norm_le a).trans (le_mul_of_one_le_left (pos a).le (one z))))

lemma triangle (z w : K) (a : Option K) :
    chord z (some w) ≤ max (chord z a) (chord w a) := by
  set b := max (chord z a) (chord w a)
  have hl : chord z a ≤ b := le_max_left _ _
  have hr : chord w a ≤ b := le_max_right _ _
  have hb := (nonneg z a).trans hl
  have hz := pos z
  have hw := pos w
  rw [chord,div_le_iff₀ (mul_pos hz hw)]
  cases a with
  | none =>
    rw [chord,div_le_iff₀ hz] at hl
    rw [chord,div_le_iff₀ hw] at hr
    refine (sub z w).trans (max_le ((norm_le z).trans ?_) ((norm_le w).trans ?_))
    · linarith [mul_le_mul_of_nonneg_left hr hz.le]
    · linarith [mul_le_mul_of_nonneg_left hl hw.le]
  | some a =>
    have ha := pos a
    rw [chord,div_le_iff₀ (mul_pos hz ha)] at hl
    rw [chord,div_le_iff₀ (mul_pos hw ha)] at hr
    apply le_of_mul_le_mul_right _ ha
    conv_lhs => rw [m, mul_max_of_nonneg _ _ (norm_nonneg _),mul_one]
    apply max_le
    · have h := sub (z-a) (w-a)
      rw [sub_sub_sub_cancel_right] at h
      apply h.trans
      apply max_le
      · apply hl.trans
        nlinarith [mul_le_mul_of_nonneg_right (one w) (show 0 ≤ b*(m z*m a) by positivity)]
      · apply hr.trans
        change b*(m w*m a) ≤ b*(m z*m w)*m a
        nlinarith [mul_le_mul_of_nonneg_right (one z) (show 0 ≤ b*(m w*m a) by positivity)]
    · have h := sub ((z-a)*w) ((w-a)*z)
      rw [show (z-a)*w-(w-a)*z = (z-w)*a by ring,norm_mul,norm_mul,norm_mul] at h
      apply h.trans
      change _ ≤ b*(m z*m w)*m a
      apply max_le
      · exact (mul_le_mul hl (norm_le w) (norm_nonneg _) (by positivity)).trans_eq (by ring)
      · exact (mul_le_mul hr (norm_le z) (norm_nonneg _) (by positivity)).trans_eq (by ring)

omit [IsUltrametricDist K] in
theorem log_bound {z w : K} (hne : z ≠ w) :
    1 - chord z (some w) ≤ kernel z w := by
  have hp := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hd := mul_pos (pos z) (pos w)
  have h := log_le_sub_one_of_pos (div_pos hp hd)
  rw [log_div hp.ne' hd.ne',log_mul (pos z).ne' (pos w).ne'] at h
  rw [chord,kernel,if_neg hne]
  linarith

theorem kernel_nonneg (z w : K) : 0 ≤ kernel z w := by
  by_cases h : z = w
  · simp [kernel,h]
  exact (sub_nonneg.mpr (le _ _)).trans (log_bound h)

def weight (z : K) (a : Option K) := 1 - chord z a

lemma weight_nn (z : K) (a : Option K) : 0 ≤ weight z a := sub_nonneg.mpr (le _ _)

omit [IsUltrametricDist K] in
lemma weight_le (z : K) (a : Option K) : weight z a ≤ 1 := sub_le_self _ (nonneg _ _)

theorem product {z w : K} (hne : z ≠ w) (a : Option K) :
    weight z a * weight w a ≤ kernel z w := by
  have ht := (sub_le_sub_left (triangle z w a) 1).trans (log_bound hne)
  refine le_trans ?_ ht
  rcases le_total (chord z a) (chord w a) with h|h
  · rw [max_eq_right h]
    exact mul_le_of_le_one_left (weight_nn _ _) (weight_le _ _)
  rw [max_eq_left h]
  exact mul_le_of_le_one_right (weight_nn _ _) (weight_le _ _)

#print axioms triangle
#print axioms kernel_nonneg
#print axioms product
end LocalChord
