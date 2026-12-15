import ChebBernstein

/-! Green height coordinates for a finite complex orbit.
Only finite sums use the selected inverse branch. -/
noncomputable section
open Real
namespace SweepBase

def u (z : ℂ) : ℂ := (ChebBernstein.preimage z).choose

lemma u_ne (z : ℂ) : u z ≠ 0 := (ChebBernstein.preimage z).choose_spec.1

lemma u_le (z : ℂ) : ‖u z‖ ≤ 1 := (ChebBernstein.preimage z).choose_spec.2.1

lemma J_u (z : ℂ) : ChebBernstein.J (u z) = z :=
  (ChebBernstein.preimage z).choose_spec.2.2

def G (z : ℂ) : ℝ := -log ‖u z‖

def defect (z : ℂ) : ℝ := 1 - ‖u z‖^2

lemma G_nonneg (z : ℂ) : 0 ≤ G z :=
  neg_nonneg.mpr (log_nonpos (norm_nonneg _) (u_le z))

lemma defect_nonneg (z : ℂ) : 0 ≤ defect z := by
  unfold defect
  nlinarith [u_le z, norm_nonneg (u z)]

lemma defect_le (z : ℂ) : defect z ≤ 1 := sub_le_self _ (sq_nonneg _)

lemma defect_le_G (z : ℂ) : defect z ≤ 2 * G z := by
  have h := log_le_sub_one_of_pos (pow_pos (norm_pos_iff.mpr (u_ne z)) 2)
  rw [log_pow, Nat.cast_ofNat] at h
  unfold defect G
  linarith

lemma norm_bound (z : ℂ) : ‖z‖ ≤ ‖u z‖⁻¹ := by
  have h := norm_add_le (u z) 1
  rw [norm_one] at h
  calc
    ‖z‖ = ‖(u z + 1)‖ ^ 2 / 4 / ‖u z‖ := by
      conv => lhs; rw [← J_u z, ChebBernstein.J, norm_div, norm_div, norm_pow, Complex.norm_ofNat]
    _ ≤ 1 / ‖u z‖ := div_le_div_of_nonneg_right (by
      nlinarith [u_le z, norm_nonneg (u z + 1)]) (norm_nonneg _)
    _ = _ := one_div _

lemma max_log (z : ℂ) : log (max 1 ‖z‖) ≤ G z := by
  have hp := norm_pos_iff.mpr (u_ne z)
  rw [G, ← log_inv]
  exact log_le_log (lt_max_of_lt_left one_pos)
    (max_le (one_le_inv₀ hp |>.mpr (u_le z)) (norm_bound z))

end SweepBase
#print axioms SweepBase.max_log
#print axioms SweepBase.defect_le_G
