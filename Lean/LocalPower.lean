import LocalDiscrete
import LocalResidueDegree
import LocalLiftNorm

/-!
The homogeneous Fermat estimate for points of bounded local degree.
The exponent 1/D accounts for ramification, including in the chart
at infinity where the reciprocal is in the open unit ball.
-/
noncomputable section
open Real Polynomial LocalPadic LocalChord
namespace LocalPower

lemma relax (p : Nat.Primes) {D : ℕ} (hD : 0 < D) :
    1/(p.val:ℝ) ≤ 1/exp (log (p.val:ℝ)/D) := by
  have hp : 0 < (p.val:ℝ) := Nat.cast_pos.mpr p.property.pos
  have ht : 1 ≤ (p.val:ℝ) := by exact_mod_cast p.property.one_lt.le
  have hd : 1 ≤ (D:ℝ) := by exact_mod_cast hD
  apply one_div_le_one_div_of_le (exp_pos _)
  exact (exp_le_exp.mpr (div_le_self (log_nonneg ht) hd)).trans_eq (exp_log hp)

lemma power (p : Nat.Primes) {D : ℕ} (hD : 0 < D) {x : ℝ}
    (h : x^D ≤ 1/(p.val:ℝ)) : x ≤ 1/exp (log (p.val:ℝ)/D) := by
  have ht : (D:ℝ) ≠ 0 := (Nat.cast_pos.mpr hD).ne'
  apply le_of_pow_le_pow_left₀ hD.ne' (by positivity)
  rw [div_pow,one_pow,← exp_nat_mul,mul_div_cancel₀ _ ht,
    exp_log (Nat.cast_pos.mpr p.property.pos)]
  exact h

theorem bound (p : Nat.Primes) {D n : ℕ} (hD : 0 < D) (hn : 2 ≤ n)
    (hd : ∀ i : ℕ, 1 ≤ i → i ≤ D → p.val^i-1 ∣ n-1)
    {z : K p} (hq : ∃ Q : Polynomial ℚ_[p.val], Q ≠ 0 ∧ Q.natDegree ≤ D ∧ aeval z Q = 0) :
    ‖z^n-z‖ ≤ (1/exp (log (p.val:ℝ)/D)) * m z^(n+1) := by
  rcases le_or_gt ‖z‖ 1 with hz|hz
  · rw [m,max_eq_left hz,one_pow,mul_one]
    exact power p hD (LocalDiscrete.difference p hq
      (LocalResidueDegree.small_le p hn hd hz hq))
  have hi : ‖z⁻¹‖ < 1 := by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ hz
  have hb := power p hD (LocalDiscrete.inverse p hq hi)
  have hp : 0 < ‖z‖ := zero_lt_one.trans hz
  rw [norm_inv,← one_div,div_le_iff₀ hp] at hb
  have hl := pow_le_pow_right₀ hz.le (show 1 ≤ n by omega)
  rw [pow_one] at hl
  apply (LocalChord.sub _ _).trans
  rw [norm_pow,max_eq_left hl,m,max_eq_right hz.le,pow_succ',← mul_assoc]
  exact le_mul_of_one_le_left (by positivity) hb

#print axioms LocalPower.relax
#print axioms LocalPower.power
#print axioms LocalPower.bound
end LocalPower

