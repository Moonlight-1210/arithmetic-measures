import RadialRefund

/-!
A radius with exponentially small displacement and a diagonal
charge of order 1 / sqrt d.
-/
noncomputable section
open Real RadialEnergy
namespace RadialDepth

def r (d : ℝ) := 1 - exp (-sqrt d)

variable {d : ℝ}

lemma sqrt_lower (hd : 4 ≤ d) : 2 ≤ sqrt d :=
  Real.le_sqrt_of_sq_le (by linarith)

lemma half (hd : 4 ≤ d) : 1/2 ≤ r d := by
  have hh : 2 ≤ exp (sqrt d) := by
    linarith [sqrt_lower hd,add_one_le_exp (sqrt d)]
  have hl := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 2) hh
  rw [r,exp_neg,← one_div]
  linarith

theorem radius (hd : 4 ≤ d) : 0 < r d ∧ r d < 1 :=
  ⟨lt_of_lt_of_le (by norm_num) (half hd),sub_lt_self _ (exp_pos _)⟩

theorem price (hd : 4 ≤ d) : -log (r d) ≤ 2 * exp (-sqrt d) := by
  have hr := (radius hd).1
  rw [← log_inv]
  apply (log_le_sub_one_of_pos (inv_pos.mpr hr)).trans
  have he : (r d)⁻¹ - 1 = exp (-sqrt d) / r d := by
    rw [← one_div, div_sub_one hr.ne',r,sub_sub_cancel]
  rw [he, div_le_iff₀ hr]
  linarith [mul_le_mul_of_nonneg_left (half hd) (exp_pos (-sqrt d)).le]

lemma formula (d : ℝ) : L (r d) = log 4 + 2*sqrt d := by
  rw [L,r,sub_sub_cancel,log_exp]
  ring

lemma sqrt_charge (hd : 4 ≤ d) : L (r d) / d ≤ 3 / sqrt d := by
  have hp : 0 < d := by linarith
  have h₄ : log 4 ≤ 2 := by
    rw [show (4:ℝ) = 2*2 by norm_num, log_mul (by norm_num) (by norm_num)]
    linarith [log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)]
  have hl : L (r d) ≤ 3*sqrt d := by rw [formula]; linarith [sqrt_lower hd]
  rw [div_le_div_iff₀ hp (sqrt_pos.mpr hp)]
  exact (mul_le_mul_of_nonneg_right hl (sqrt_nonneg d)).trans_eq
    (by rw [mul_assoc,mul_self_sqrt hp.le])

theorem charge (hd : 4 ≤ d) : L (r d) / d ≤ 8 / log d := by
  have hp : 0 < d := by linarith
  have ht : 1 < d := by linarith
  have hl := log_le_sub_one_of_pos (sqrt_pos.mpr hp)
  rw [log_sqrt hp.le] at hl
  apply (sqrt_charge hd).trans
  rw [div_le_div_iff₀ (sqrt_pos.mpr hp) (log_pos ht)]
  linarith [sqrt_lower hd]

lemma difference (hd : 4 ≤ d) : 0 ≤ L (r d) - L ((r d)^2) := by
  obtain ⟨hr,hr1⟩ := radius hd
  have hh : log (1-r d) ≤ log (1-(r d)^2) :=
    log_le_log (sub_pos.mpr hr1) (by nlinarith)
  unfold L
  linarith

#print axioms RadialDepth.radius
#print axioms RadialDepth.price
#print axioms RadialDepth.sqrt_charge
#print axioms RadialDepth.charge
#print axioms RadialDepth.difference
end RadialDepth

