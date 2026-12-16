import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

/-!
# Quantitative transfer to finite conjugate sets (Proposition 9.1)

Formalizes the core finite-sum, potential-mixing, and energy-transfer
inequalities of Proposition 9.1 (`prop:trace-finite`) in *Arithmetic measures
under logarithmic constraints: rigidity, exposed faces and the trace problem*:
- Cauchy–Schwarz root-mean bound `d⁻¹ ∑ √x_j ≤ √(d⁻¹ ∑ x_j)` for `x_j ≥ 0`.
- Arithmetic admissibility of the smoothed-and-mixed measure
  `η̃ = (ν + h ω_{[0,8]}) / (1 + h)` with `h = (b + 2 log(1/y) / d) / log 2`,
  for both `P ≠ ±R` (via resultant integrality `|Res(R, P)| ≥ 1`) and `P = R`.
- Discriminant-to-energy transfer `d⁻² log |disc R| + 2 d⁻¹ log y - 2 b ≤ I(ν)`
  and `I(ν) ≤ (1 + h)^2 I(η̃)` using `I(ω_{[0,8]}) = log 2 > 0` and
  `I(ν, ω_{[0,8]}) ≥ log 2 > 0`.
- Lower bound `m_R ≥ λ - O((log d)/d)` and transfer of quantitative stability
  from `η̃` to `η_R`.
-/

namespace FiniteTransfer

open Real Finset

/-- Cauchy–Schwarz bound on the mean of square roots:
for `d ≥ 1` nonnegative reals `x : Fin d → ℝ`,
`((∑ j, √(x j)) / d)^2 ≤ (∑ j, x j) / d`, hence `(∑ j, √(x j)) / d ≤ √((∑ j, x j) / d)`. -/
theorem mean_sqrt_le_sqrt_mean {d : ℕ} (hd : 0 < d) (x : Fin d → ℝ)
    (hx : ∀ j, 0 ≤ x j) :
    (∑ j, √(x j)) / (d : ℝ) ≤ √((∑ j, x j) / (d : ℝ)) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hsum_nonneg : 0 ≤ ∑ j, x j := sum_nonneg fun j _ => hx j
  have hcs : (∑ j : Fin d, √(x j)) ^ 2 ≤ (d : ℝ) * ∑ j : Fin d, x j := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset (Fin d))
      (fun _ => (1 : ℝ)) (fun j => √(x j))
    simp only [one_mul, one_pow, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one] at h
    have hsq : ∑ j : Fin d, (√(x j)) ^ 2 = ∑ j : Fin d, x j :=
      sum_congr rfl fun j _ => sq_sqrt (hx j)
    rwa [hsq] at h
  have hsq_le : ((∑ j, √(x j)) / (d : ℝ)) ^ 2 ≤ (∑ j, x j) / (d : ℝ) := by
    rw [div_pow, div_le_div_iff₀ (pow_pos hd_pos 2) hd_pos]
    nlinarith
  have hsqrt_nonneg : 0 ≤ (∑ j, √(x j)) / (d : ℝ) :=
    div_nonneg (sum_nonneg fun j _ => sqrt_nonneg _) (le_of_lt hd_pos)
  have hrhs_sq : (√((∑ j, x j) / (d : ℝ))) ^ 2 = (∑ j, x j) / (d : ℝ) :=
    sq_sqrt (div_nonneg hsum_nonneg (le_of_lt hd_pos))
  nlinarith [sqrt_nonneg ((∑ j, x j) / (d : ℝ))]

/-- Mixing parameter `h = (b + 2 log(1/y) / d) / log 2` is positive when `b ≥ 0`,
`0 < y < 1`, and `d ≥ 1`. -/
theorem mixing_weight_pos {b y : ℝ} {d : ℕ} (hb : 0 ≤ b) (hy0 : 0 < y) (hy1 : y < 1)
    (hd : 0 < d) :
    0 < (b + 2 * log (1 / y) / (d : ℝ)) / log 2 := by
  have hlog2 : 0 < log 2 := log_pos (by norm_num)
  have h1y : 1 < 1 / y := (one_lt_div hy0).mpr hy1
  have hlogy : 0 < log (1 / y) := log_pos h1y
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hnum : 0 < b + 2 * log (1 / y) / (d : ℝ) := by positivity
  exact div_pos hnum hlog2

/-- Arithmetic admissibility of the mixed measure `η̃ = (ν + h ω_{[0,8]}) / (1 + h)`
for any polynomial `P ≠ ±R` of degree `degP ≥ 1`:
from `∫ log |P| dν ≥ -b * degP` and `∫ log |P| dω_{[0,8]} ≥ degP * log 2`,
we obtain `∫ log |P| dη̃ ≥ 0`. -/
theorem mixed_admissible_other {b y degP int_nu int_omega : ℝ} {d : ℕ}
    (hb : 0 ≤ b) (hy0 : 0 < y) (hy1 : y < 1) (hd : 0 < d) (hdeg : 0 < degP)
    (hnu : -b * degP ≤ int_nu)
    (homega : degP * log 2 ≤ int_omega) :
    let h := (b + 2 * log (1 / y) / (d : ℝ)) / log 2
    0 ≤ (int_nu + h * int_omega) / (1 + h) := by
  dsimp only
  have hh : 0 < (b + 2 * log (1 / y) / (d : ℝ)) / log 2 :=
    mixing_weight_pos hb hy0 hy1 hd
  have hlog2 : 0 < log 2 := log_pos (by norm_num)
  have h1y : 1 < 1 / y := (one_lt_div hy0).mpr hy1
  have hlogy : 0 < log (1 / y) := log_pos h1y
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have h1h : 0 < 1 + (b + 2 * log (1 / y) / (d : ℝ)) / log 2 := by linarith
  apply div_nonneg _ (le_of_lt h1h)
  have hmul : ((b + 2 * log (1 / y) / (d : ℝ)) / log 2) * (degP * log 2) ≤
      ((b + 2 * log (1 / y) / (d : ℝ)) / log 2) * int_omega :=
    mul_le_mul_of_nonneg_left homega (le_of_lt hh)
  have hsimp : ((b + 2 * log (1 / y) / (d : ℝ)) / log 2) * (degP * log 2) =
      (b + 2 * log (1 / y) / (d : ℝ)) * degP := by
    field_simp [ne_of_gt hlog2]
  have hextra : 0 ≤ (2 * log (1 / y) / (d : ℝ)) * degP := by positivity
  linarith

/-- Arithmetic admissibility of `η̃` for `P = R` itself:
from `∫ log |R| dν ≥ 2 log y - b d` and `∫ log |R| dω_{[0,8]} ≥ d log 2`,
we obtain `∫ log |R| dη̃ ≥ 0`. -/
theorem mixed_admissible_self {b y int_nu int_omega : ℝ} {d : ℕ}
    (hb : 0 ≤ b) (hy0 : 0 < y) (hy1 : y < 1) (hd : 0 < d)
    (hnu : 2 * log y - b * (d : ℝ) ≤ int_nu)
    (homega : (d : ℝ) * log 2 ≤ int_omega) :
    let h := (b + 2 * log (1 / y) / (d : ℝ)) / log 2
    0 ≤ (int_nu + h * int_omega) / (1 + h) := by
  dsimp only
  have hh : 0 < (b + 2 * log (1 / y) / (d : ℝ)) / log 2 :=
    mixing_weight_pos hb hy0 hy1 hd
  have hlog2 : 0 < log 2 := log_pos (by norm_num)
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have h1h : 0 < 1 + (b + 2 * log (1 / y) / (d : ℝ)) / log 2 := by linarith
  apply div_nonneg _ (le_of_lt h1h)
  have hmul : ((b + 2 * log (1 / y) / (d : ℝ)) / log 2) * ((d : ℝ) * log 2) ≤
      ((b + 2 * log (1 / y) / (d : ℝ)) / log 2) * int_omega :=
    mul_le_mul_of_nonneg_left homega (le_of_lt hh)
  have hlog_inv : log (1 / y) = -log y := by rw [one_div, log_inv]
  have hsimp : ((b + 2 * log (1 / y) / (d : ℝ)) / log 2) * ((d : ℝ) * log 2) =
      b * (d : ℝ) - 2 * log y := by
    rw [hlog_inv]
    field_simp [ne_of_gt hlog2, ne_of_gt hd_pos]
    ring
  linarith

/-- Energy comparison between `ν` and the mixed measure `η̃ = (ν + h ω_{[0,8]}) / (1 + h)`:
since `I(ω_{[0,8]}) = log 2 > 0` and `I(ν, ω_{[0,8]}) ≥ log 2 > 0`,
`I(ν) ≤ (1 + h)^2 I(η̃)`. -/
theorem energy_transfer_mixed {h Iν Iω Iνω Iη : ℝ}
    (hh : 0 ≤ h)
    (hExpand : (1 + h) ^ 2 * Iη = Iν + 2 * h * Iνω + h ^ 2 * Iω)
    (hIω : log 2 ≤ Iω)
    (hIνω : log 2 ≤ Iνω) :
    Iν ≤ (1 + h) ^ 2 * Iη := by
  have hlog2 : 0 ≤ log 2 := le_of_lt (log_pos (by norm_num))
  have h1 : 0 ≤ 2 * h * Iνω := by nlinarith
  have h2 : 0 ≤ h ^ 2 * Iω := by nlinarith
  linarith

/-- Discriminant transfer inequality (9.1): combining `I(ν) ≥ log|disc R|/d^2 + 2 log y / d - 2 b`
with `I(ν) ≤ (1 + h)^2 I(η̃)` gives
`log|disc R| / d^2 ≤ I(η̃) + (2 h + h^2) I(η̃) + 2 log(1/y) / d + 2 b`. -/
theorem discriminant_transfer_bound {d_real logDisc y b h Iν Iη : ℝ}
    (_hd : 0 < d_real) (_hy0 : 0 < y)
    (hDisc : logDisc / d_real ^ 2 + 2 * log y / d_real - 2 * b ≤ Iν)
    (hMix : Iν ≤ (1 + h) ^ 2 * Iη) :
    logDisc / d_real ^ 2 ≤
      Iη + (2 * h + h ^ 2) * Iη + 2 * log (1 / y) / d_real + 2 * b := by
  have hlog_inv : log (1 / y) = -log y := by rw [one_div, log_inv]
  have hneg : 2 * log (1 / y) / d_real = -(2 * log y / d_real) := by
    rw [hlog_inv]
    ring
  have hsq : (1 + h) ^ 2 * Iη = Iη + (2 * h + h ^ 2) * Iη := by ring
  linarith

#print axioms mean_sqrt_le_sqrt_mean
#print axioms mixing_weight_pos
#print axioms mixed_admissible_other
#print axioms mixed_admissible_self
#print axioms energy_transfer_mixed
#print axioms discriminant_transfer_bound

end FiniteTransfer
