import TraceFull
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-!
Estimates for compact-interval arithmetic rigidity. The chart
(A+B u²)/(1+u²) is chosen with |s| ≤ 1. The lower bound holds at both
endpoints and all complex roots. This file also treats the real logarithmic
kernel under reciprocal folding, and its implications for energies.
-/
noncomputable section
open MeasureTheory Real TracePoisson
open scoped Classical

namespace IntervalRigidity

def num (A B : ℂ) (s : ℝ) := A + B * (s : ℂ)^2

/-- Average of the two linear factors in the numerator after the
Cayley substitution. The constant numerator is a separate case. -/
def numMean (A B r : ℂ) (s y : ℝ) : ℝ :=
  if B = 0 then log ‖A‖ else
    log ‖B‖ + (circleAverage (cayleyLog ((s : ℂ)-r) ((y:ℂ)*Complex.I)) 0 1
      + circleAverage (cayleyLog ((s : ℂ)+r) ((y:ℂ)*Complex.I)) 0 1)

def chartMean (A B r : ℂ) (s y : ℝ) : ℝ :=
  numMean A B r s y - log (s^2 + (1+y)^2)

theorem numerator (A B r : ℂ) (s y : ℝ) (hy : 0 < y)
    (hr : B ≠ 0 → r^2 = -A / B) :
    log (max (‖B‖*y^2) ‖num A B s‖) ≤ numMean A B r s y := by
  by_cases hb : B = 0
  · simp [hb, num, numMean]
  have h := paired_truncation (s:ℂ) r ((y:ℂ)*Complex.I)
    (mul_ne_zero (Complex.ofReal_ne_zero.mpr hy.ne') Complex.I_ne_zero)
  have he : num A B s = B * ((s:ℂ)^2-r^2) := by
    rw [num,hr hb]
    field_simp
    ring
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hy,Complex.norm_I,mul_one] at h
  rw [numMean,if_neg hb,he,norm_mul,← mul_max_of_nonneg _ _ (norm_nonneg B),
    log_mul (norm_ne_zero_iff.mpr hb) (by positivity)]
  exact add_le_add le_rfl h

lemma scale_bound (A B : ℂ) (s y : ℝ) (hs : s^2 ≤ 1) (hy : 0 < y)
    (hy' : y ≤ 1) (hd : 4 ≤ ‖B-A‖) :
    max (y^2/2) (‖num A B s‖/(1+s^2)) * (1+s^2) ≤
      max (‖B‖*y^2) ‖num A B s‖ := by
  have hp : 0 < 1+s^2 := by positivity
  rw [max_mul_of_nonneg _ _ hp.le,div_mul_cancel₀ _ hp.ne']
  apply max_le _ (le_max_right _ _)
  have hu : y^2 / 2 * (1+s^2) ≤ y^2 := by
    nlinarith [mul_nonneg (sq_nonneg y) (sub_nonneg.mpr hs)]
  by_cases hB : 1 ≤ ‖B‖
  · exact hu.trans ((le_mul_of_one_le_left (sq_nonneg y) hB).trans (le_max_left _ _))
  have ht : ‖B-A‖ ≤ ‖B‖*(1+s^2)+‖num A B s‖ := by
    have he : B-A = B*((1+s^2:ℝ):ℂ) - num A B s := by
      simp only [num, Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_pow]
      ring
    rw [he]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp]
  apply hu.trans
  apply le_trans _ (le_max_right _ _)
  have h1 := mul_le_mul_of_nonneg_right (le_of_not_ge hB) hp.le
  nlinarith

/-- The compact analogue of the half-line root truncation. -/
theorem chart_lower (A B r : ℂ) (s y : ℝ) (hs : s^2 ≤ 1) (hy : 0 < y)
    (hy' : y ≤ 1) (hd : 4 ≤ ‖B-A‖) (hr : B ≠ 0 → r^2 = -A / B) :
    log (max (y^2/2) (‖num A B s‖/(1+s^2))) - 2*y ≤ chartMean A B r s y := by
  have h1 := (log_le_log (by positivity) (scale_bound A B s y hs hy hy' hd)).trans
    (numerator A B r s y hy hr)
  rw [log_mul (by positivity) (by positivity)] at h1
  have h2 : s^2+(1+y)^2 ≤ (1+s^2)*(1+y)^2 := by
    nlinarith [mul_nonneg (sq_nonneg s) (show 0 ≤ (1+y)^2 - 1 by nlinarith)]
  have h3 := log_le_log (by positivity) h2
  rw [log_mul (by positivity) (by positivity),log_pow] at h3
  norm_num at h3
  unfold chartMean
  linarith [log_le_sub_one_of_pos (show 0 < 1+y by positivity)]

/-- The difference factorization used in the abelian-variety application. -/
theorem folded_log (x y c : ℝ) (hx : 0 < x) (hy : 0 < y)
    (hxy : x ≠ y) (hpair : x ≠ c^2/y) :
    log |(x+c^2/x)-(y+c^2/y)| = log |x-y| + log |x-c^2/y| - log x := by
  have he : (x+c^2/x)-(y+c^2/y) = (x-y)*(x-c^2/y)/x := by
    field_simp
    ring
  rw [he,abs_div,abs_of_pos hx,abs_mul,
    log_div (mul_ne_zero (abs_ne_zero.mpr (sub_ne_zero.mpr hxy))
      (abs_ne_zero.mpr (sub_ne_zero.mpr hpair))) hx.ne',
    log_mul (abs_ne_zero.mpr (sub_ne_zero.mpr hxy))
      (abs_ne_zero.mpr (sub_ne_zero.mpr hpair))]

theorem inverted_log (x y c : ℝ) (hx : 0 < x) (hy : 0 < y)
    (hc : 0 < c) (hxy : x ≠ y) :
    log |c^2/x-c^2/y| = log |x-y| + 2*log c - log x - log y := by
  have he : c^2/x-c^2/y = c^2*(y-x)/(x*y) := by field_simp
  have hp := abs_pos.mpr (sub_ne_zero.mpr hxy)
  rw [he,abs_div,abs_mul,abs_of_pos (by positivity : 0 < c^2),abs_sub_comm y x,
    abs_of_pos (by positivity : 0 < x*y), log_div (by positivity) (by positivity),
    log_mul (by positivity) hp.ne', log_mul hx.ne' hy.ne',log_pow]
  norm_num
  ring

/-- At c=1 and L=0 this also forces the signed energy of the difference
with the inverted measure to vanish. -/
theorem fold_rigidity (E Ei C Ef L b : ℝ)
    (hE : 0 ≤ E) (hi : Ei = E + 2*b - 2*L)
    (hf : Ef = E + C - L) (hneg : E + Ei - 2*C ≤ 0) (hcap : Ef ≤ 0) :
    2*E + b ≤ 2*L ∧ (b = 0 → L = 0 → E = 0 ∧ Ef = 0 ∧ E + Ei - 2*C = 0) := by
  refine ⟨by linarith, ?_⟩
  intro _ _
  exact ⟨by linarith,by linarith,by linarith⟩

#print axioms chart_lower
#print axioms folded_log
#print axioms inverted_log
#print axioms fold_rigidity
end IntervalRigidity

