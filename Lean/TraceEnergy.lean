import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp
open Filter
namespace TraceBarrier
noncomputable section
variable {ι : Type*}

def radius (z : ℂ) : ℝ := max 1 ‖z‖
def loss (z : ℂ) : ℝ := Real.log (radius z)
def kernel (T : ℝ) (z w : ℂ) : ℝ :=
  Real.log (max (Real.exp (-T) * radius z * radius w) ‖z - w‖) - loss z - loss w

theorem radius_pos (z : ℂ) : 0 < radius z := lt_of_lt_of_le one_pos (le_max_left _ _)
theorem loss_nonneg (z : ℂ) : 0 ≤ loss z := Real.log_nonneg (le_max_left _ _)

theorem kernel_cont (T : ℝ) : Continuous (fun x : ℂ × ℂ => kernel T x.1 x.2) := by
  unfold kernel loss radius
  have h (z w : ℂ) : max (Real.exp (-T) * max 1 ‖z‖ * max 1 ‖w‖) ‖z - w‖ ≠ 0 := by
    positivity
  fun_prop (disch := intro x; first | exact h _ _ | positivity)

theorem kernel_diag (T : ℝ) (z : ℂ) : kernel T z z = -T := by
  have hz := radius_pos z
  unfold kernel loss
  rw [sub_self, norm_zero, max_eq_left (by positivity),
    Real.log_mul (by positivity) hz.ne', Real.log_mul (by positivity) hz.ne', Real.log_exp]
  ring

theorem kernel_bounds (T : ℝ) (hT : 0 ≤ T) (z w : ℂ) :
    -T ≤ kernel T z w ∧ kernel T z w ≤ Real.log 2 := by
  have hz := radius_pos z
  have hw := radius_pos w
  have hU : ‖z-w‖ ≤ 2 * radius z * radius w := by
    have h₁ : ‖z‖ ≤ radius z * radius w :=
      (le_max_right (1:ℝ) ‖z‖).trans (le_mul_of_one_le_right hz.le (le_max_left _ _))
    have h₂ : ‖w‖ ≤ radius z * radius w :=
      (le_max_right (1:ℝ) ‖w‖).trans (le_mul_of_one_le_left hw.le (le_max_left _ _))
    linarith [norm_sub_le z w]
  have h₁ := Real.log_le_log (show 0 < Real.exp (-T) * radius z * radius w by positivity)
    (le_max_left _ ‖z - w‖)
  have h₂ := Real.log_le_log
    (show 0 < max (Real.exp (-T) * radius z * radius w) ‖z - w‖ by positivity)
    (max_le (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (show Real.exp (-T) ≤ 2 by linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr hT)]) hz.le)
      hw.le) hU)
  rw [Real.log_mul (by positivity) hw.ne', Real.log_mul (by positivity) hz.ne', Real.log_exp] at h₁
  rw [Real.log_mul (by positivity) hw.ne', Real.log_mul (by positivity) hz.ne'] at h₂
  unfold kernel loss
  constructor <;> linarith

open scoped Classical in
theorem kernel_raw (T : ℝ) (z w : ℂ) :
    Real.log ‖z - w‖ - (if z = w then T else 0) ≤ kernel T z w + loss z + loss w := by
  by_cases h : z = w
  · subst w
    rw [kernel_diag, sub_self, norm_zero, Real.log_zero, if_pos rfl]
    linarith [loss_nonneg z]
  · rw [if_neg h, sub_zero]
    unfold kernel
    rw [add_right_comm _ (loss z) (loss w), sub_add_cancel, sub_add_cancel]
    exact Real.log_le_log (norm_pos_iff.mpr (sub_ne_zero.mpr h)) (le_max_right _ _)

def height (S : Finset ℂ) (ell : ℝ) := ell + ∑ z ∈ S, loss z
def block (T : ℝ) (S R : Finset ℂ) := ∑ z ∈ S, ∑ w ∈ R, kernel T z w

open scoped Classical in
theorem block_bound (S R : Finset ℂ) (T u v : ℝ)
    (hraw : 0 ≤ (∑ z ∈ S, ∑ w ∈ R, Real.log ‖z-w‖) + u * R.card + v * S.card) :
    -(∑ z ∈ S, if z ∈ R then T else 0) ≤
      block T S R + height S u * R.card + height R v * S.card := by
  have h := Finset.sum_le_sum (s := S) fun z _ =>
    Finset.sum_le_sum (s := R) fun w _ => kernel_raw T z w
  simp only [Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.sum_add_distrib,
    Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum] at h
  unfold block height
  linarith

theorem weighted_block_bound (s : Finset ι) (S : ι → Finset ℂ)
    (a ell : ι → ℝ) (T : ℝ) (ha : ∀ i ∈ s, 0 ≤ a i)
    (hdisj : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (S i) (S j))
    (hraw : ∀ i ∈ s, ∀ j ∈ s, 0 ≤
      (∑ z ∈ S i, ∑ w ∈ S j, Real.log ‖z-w‖) + ell i * (S j).card + ell j * (S i).card) :
    -T * (∑ i ∈ s, (a i)^2 * (S i).card) ≤
      (∑ i ∈ s, ∑ j ∈ s, a i * a j * block T (S i) (S j)) +
      2 * (∑ i ∈ s, a i * (S i).card) * (∑ i ∈ s, a i * height (S i) (ell i)) := by
  classical
  let d (i : ι) : ℝ := (S i).card
  let H (i : ι) := height (S i) (ell i)
  have hb (i : ι) (hi : i ∈ s) (j : ι) (hj : j ∈ s) :
      (if i = j then -T * ((a i)^2 * d i) else 0) ≤
        a i * a j * block T (S i) (S j) + (a i * H i) * (a j * d j)
        + (a i * d i) * (a j * H j) := by
    have h := mul_le_mul_of_nonneg_left (block_bound (S i) (S j) T (ell i) (ell j)
      (hraw i hi j hj)) (mul_nonneg (ha i hi) (ha j hj))
    by_cases hij : i = j
    · subst j
      rw [if_pos rfl]
      have hdiag : (∑ z ∈ S i, if z ∈ S i then T else 0) = d i * T := by
        calc
          _ = ∑ _z ∈ S i, T := Finset.sum_congr rfl fun _ hz => if_pos hz
          _ = _ := by simp [d]
      rw [hdiag] at h
      unfold H d at *
      linarith
    · rw [if_neg hij]
      have hoff : (∑ z ∈ S i, if z ∈ S j then T else 0) = 0 :=
        Finset.sum_eq_zero fun _ hz => if_neg (Finset.disjoint_left.mp (hdisj i hi j hj hij) hz)
      rw [hoff] at h
      unfold H d at *
      linarith
  have h := Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => hb i hi j hj
  simp only [Finset.sum_ite_eq, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul] at h
  have hs : (∑ i ∈ s, if i ∈ s then -T * ((a i)^2 * d i) else 0) =
      -T * (∑ i ∈ s, (a i)^2 * d i) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ hi => if_pos hi
  rw [hs] at h
  change -T * (∑ i ∈ s, (a i)^2 * d i) ≤
    (∑ i ∈ s, ∑ j ∈ s, a i * a j * block T (S i) (S j)) +
    2 * (∑ i ∈ s, a i * d i) * (∑ i ∈ s, a i * H i)
  linarith

#print axioms kernel_cont
#print axioms kernel_bounds
#print axioms weighted_block_bound

end
end TraceBarrier

