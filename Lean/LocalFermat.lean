import LocalResidue
import Mathlib.FieldTheory.Finite.Basic

/-!
A homogeneous Fermat estimate for rational points, uniform over the
two affine charts of the projective line.
-/
noncomputable section
open LocalPadic LocalChord
namespace LocalFermat

variable {p n : ℕ} [Fact p.Prime]

lemma fermat (hn : 2 ≤ n) (hd : p-1 ∣ n-1) (x : ZMod p) : x^n = x := by
  by_cases h : x = 0
  · rw [h,zero_pow (by omega : n ≠ 0)]
  have ht := FiniteField.pow_card_sub_one_eq_one x h
  rw [ZMod.card] at ht
  obtain ⟨t,ht'⟩ := hd
  have he : n = (p-1)*t+1 := by omega
  rw [he,pow_succ,pow_mul,ht,one_pow,one_mul]

lemma integral (hn : 2 ≤ n) (hd : p-1 ∣ n-1) {x : ℚ_[p]} (hx : ‖x‖ ≤ 1) :
    ‖x^n-x‖ ≤ 1 / (p:ℝ) := by
  let y : ℤ_[p] := ⟨x,hx⟩
  have he : PadicInt.toZModPow 1 (y^n) = PadicInt.toZModPow 1 y := by
    rw [map_pow]
    have ht : ∀ v : ZMod (p^1), v^n = v := by rw [pow_one]; exact fermat hn hd
    exact ht _
  have hh := LocalResidue.residue he
  rw [PadicInt.coe_pow,pow_one] at hh
  exact hh

lemma exterior (hn : 2 ≤ n) {x : ℚ_[p]} (hx : 1 < ‖x‖) :
    ‖x^n-x‖ ≤ (1/(p:ℝ))*‖x‖^(n+1) := by
  have he := Padic.norm_lt_pow_iff_norm_le_pow_sub_one x⁻¹ 0
  rw [zpow_zero,zero_sub,zpow_neg,zpow_one,norm_inv] at he
  have hu := he.mp (inv_lt_one_of_one_lt₀ hx)
  have hp : 0 < ‖x‖ := zero_lt_one.trans hx
  rw [← one_div,div_le_iff₀ hp] at hu
  apply (LocalChord.sub _ _).trans
  have hl := pow_le_pow_right₀ hx.le (show 1 ≤ n by omega)
  rw [pow_one] at hl
  rw [norm_pow,max_eq_left hl,pow_succ',← mul_assoc,one_div]
  exact le_mul_of_one_le_left (by positivity) hu

theorem small (p : Nat.Primes) {n : ℕ} (hn : 2 ≤ n) (hd : p.val - 1 ∣ n - 1)
    {z : K p} (hz : LocalResidue.rational p.val z) :
    ‖z^n-z‖ ≤ (1/(p.val:ℝ)) * (m z)^(n+1) := by
  obtain ⟨x,rfl⟩ := hz
  rw [← map_pow,← map_sub,LocalResidue.norm_map,m,LocalResidue.norm_map]
  rcases le_or_gt ‖x‖ 1 with hx|hx
  · rw [max_eq_left hx,one_pow,mul_one]
    exact integral hn hd hx
  rw [max_eq_right hx.le]
  exact exterior hn hx

#print axioms LocalFermat.integral
#print axioms LocalFermat.exterior
#print axioms LocalFermat.small
end LocalFermat

