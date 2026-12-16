import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-!
# Universal pole-cleared Blaschke zero count (Proposition 5.2)

Formalizes the core complex-analytic and Blaschke-product inequalities of
Proposition 5.2 (`prop:blaschke-zero`) in *Arithmetic measures under
logarithmic constraints: rigidity, exposed faces and the trace problem*:
- Pole-clearing linear factor bound `‖z - w‖ / max 1 ‖w‖ ≤ 1 + M` for `‖z‖ ≤ M`.
- Fundamental Blaschke identity
  `‖1 - conj w_k * w_0‖^2 - ‖w_0 - w_k‖^2 = (1 - ‖w_0‖^2) * (1 - ‖w_k‖^2)`.
- Blaschke factor upper bound on `D̄(0, r) × D̄(0, R)`:
  `‖(w_0 - w_k) / (1 - conj w_k * w_0)‖ ≤ (r + R) / (1 + r R) < 1`.
- Zero-count upper bound: `κ^N ≥ exp(-(C₂ + C₃)(D + 1))` implies
  `N ≤ ((C₂ + C₃) / log(1 / κ)) * (D + 1)`.
- Blaschke factor lower bound `‖(ψ(x) - w_k) / (1 - conj w_k * ψ(x))‖ ≥ (1/2) ‖ψ(x) - w_k‖`
  for `‖ψ(x)‖ < 1`, `‖w_k‖ < 1`.
-/

namespace BlaschkeZeroCount

open Real Complex

/-- Pole-clearing factor bound: for `‖z‖ ≤ M` and any `w : ℂ`,
`‖z - w‖ / max 1 ‖w‖ ≤ 1 + M`. -/
theorem pole_clearing_factor_le {M : ℝ} (hM : 0 ≤ M) {z w : ℂ} (hz : ‖z‖ ≤ M) :
    ‖z - w‖ / max 1 ‖w‖ ≤ 1 + M := by
  have hmax_pos : 0 < max (1 : ℝ) ‖w‖ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  rw [div_le_iff₀ hmax_pos]
  have htri : ‖z - w‖ ≤ ‖z‖ + ‖w‖ := norm_sub_le z w
  have hw_le : ‖w‖ ≤ max 1 ‖w‖ := le_max_right 1 ‖w‖
  have h1_le : 1 ≤ max (1 : ℝ) ‖w‖ := le_max_left 1 ‖w‖
  nlinarith

/-- Fundamental Blaschke modulus identity:
`‖1 - conj a * b‖^2 - ‖b - a‖^2 = (1 - ‖b‖^2) * (1 - ‖a‖^2)`. -/
theorem blaschke_norm_sq_identity (a b : ℂ) :
    ‖1 - starRingEnd ℂ a * b‖ ^ 2 - ‖b - a‖ ^ 2 = (1 - ‖b‖ ^ 2) * (1 - ‖a‖ ^ 2) := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
      ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.one_re, Complex.one_im, Complex.mul_re, Complex.mul_im,
    Complex.conj_re, Complex.conj_im]
  ring

/-- Denominator positivity for Blaschke factors on the open unit disk:
if `‖a‖ < 1` and `‖b‖ < 1`, then `0 < ‖1 - conj a * b‖`. -/
lemma blaschke_denom_pos {a b : ℂ} (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) :
    0 < ‖1 - starRingEnd ℂ a * b‖ := by
  have hprod : ‖starRingEnd ℂ a * b‖ < 1 := by
    rw [norm_mul, Complex.norm_conj]
    have ha0 : 0 ≤ ‖a‖ := norm_nonneg a
    have hb0 : 0 ≤ ‖b‖ := norm_nonneg b
    nlinarith
  have hrev : 1 - ‖starRingEnd ℂ a * b‖ ≤ ‖1 - starRingEnd ℂ a * b‖ := by
    have := norm_sub_norm_le (1 : ℂ) (starRingEnd ℂ a * b)
    rwa [norm_one] at this
  linarith

/-- Sharp Blaschke factor bound on `D̄(0, r) × D̄(0, R)` (`0 ≤ r < 1`, `0 ≤ R < 1`):
`‖(w₀ - wₖ) / (1 - conj wₖ * w₀)‖ ≤ (r + R) / (1 + r R) < 1`. -/
theorem blaschke_factor_le {r R : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (hR0 : 0 ≤ R) (hR1 : R < 1)
    {w₀ wₖ : ℂ} (hw₀ : ‖w₀‖ ≤ r) (hwₖ : ‖wₖ‖ ≤ R) :
    ‖(w₀ - wₖ) / (1 - starRingEnd ℂ wₖ * w₀)‖ ≤ (r + R) / (1 + r * R) ∧
    (r + R) / (1 + r * R) < 1 := by
  have hκ_lt : (r + R) / (1 + r * R) < 1 := by
    have hden : 0 < 1 + r * R := by nlinarith
    rw [div_lt_one hden]
    nlinarith
  refine ⟨?_, hκ_lt⟩
  have hden_pos : 0 < ‖1 - starRingEnd ℂ wₖ * w₀‖ :=
    blaschke_denom_pos (lt_of_le_of_lt hwₖ hR1) (lt_of_le_of_lt hw₀ hr1)
  have hκ_nonneg : 0 ≤ (r + R) / (1 + r * R) :=
    div_nonneg (by linarith) (by nlinarith)
  rw [norm_div]
  have hratio_nonneg : 0 ≤ ‖w₀ - wₖ‖ / ‖1 - starRingEnd ℂ wₖ * w₀‖ :=
    div_nonneg (norm_nonneg _) (le_of_lt hden_pos)
  -- Compare squares via `1 - |B|^2 = (1 - |w₀|^2)(1 - |wₖ|^2) / |1 - conj wₖ * w₀|^2`
  have hsq_le : (‖w₀ - wₖ‖ / ‖1 - starRingEnd ℂ wₖ * w₀‖) ^ 2 ≤ ((r + R) / (1 + r * R)) ^ 2 := by
    have hden_ub : ‖1 - starRingEnd ℂ wₖ * w₀‖ ≤ 1 + r * R := by
      calc ‖1 - starRingEnd ℂ wₖ * w₀‖
          ≤ ‖(1 : ℂ)‖ + ‖starRingEnd ℂ wₖ * w₀‖ := norm_sub_le _ _
        _ = 1 + ‖wₖ‖ * ‖w₀‖ := by rw [norm_one, norm_mul, Complex.norm_conj]
        _ ≤ 1 + R * r := by
            have := mul_le_mul hwₖ hw₀ (norm_nonneg _) hR0
            linarith
        _ = 1 + r * R := by ring
    have hid := blaschke_norm_sq_identity wₖ w₀
    have h1 : 1 - (‖w₀ - wₖ‖ / ‖1 - starRingEnd ℂ wₖ * w₀‖) ^ 2 =
        ((1 - ‖w₀‖ ^ 2) * (1 - ‖wₖ‖ ^ 2)) / ‖1 - starRingEnd ℂ wₖ * w₀‖ ^ 2 := by
      rw [div_pow, one_sub_div (ne_of_gt (pow_pos hden_pos 2)), hid]
    have h2 : 1 - ((r + R) / (1 + r * R)) ^ 2 =
        ((1 - r ^ 2) * (1 - R ^ 2)) / (1 + r * R) ^ 2 := by
      have hden1 : (1 + r * R) ≠ 0 := by nlinarith
      rw [div_pow, one_sub_div (pow_ne_zero 2 hden1)]
      field_simp [hden1]
      ring
    have hnum_ge : (1 - r ^ 2) * (1 - R ^ 2) ≤ (1 - ‖w₀‖ ^ 2) * (1 - ‖wₖ‖ ^ 2) := by
      have ha : 1 - r ^ 2 ≤ 1 - ‖w₀‖ ^ 2 := by nlinarith [norm_nonneg w₀]
      have hb : 1 - R ^ 2 ≤ 1 - ‖wₖ‖ ^ 2 := by nlinarith [norm_nonneg wₖ]
      have ha0 : 0 ≤ 1 - r ^ 2 := by nlinarith
      have hb0 : 0 ≤ 1 - R ^ 2 := by nlinarith
      nlinarith
    have hden_sq_le : ‖1 - starRingEnd ℂ wₖ * w₀‖ ^ 2 ≤ (1 + r * R) ^ 2 :=
      pow_le_pow_left₀ (le_of_lt hden_pos) hden_ub 2
    have hdiv_ge : ((1 - r ^ 2) * (1 - R ^ 2)) / (1 + r * R) ^ 2 ≤
        ((1 - ‖w₀‖ ^ 2) * (1 - ‖wₖ‖ ^ 2)) / ‖1 - starRingEnd ℂ wₖ * w₀‖ ^ 2 := by
      have hden1_pos : 0 < (1 + r * R) ^ 2 := by nlinarith
      have hden2_pos : 0 < ‖1 - starRingEnd ℂ wₖ * w₀‖ ^ 2 := pow_pos hden_pos 2
      have hnum0 : 0 ≤ (1 - r ^ 2) * (1 - R ^ 2) := mul_nonneg (by nlinarith) (by nlinarith)
      calc ((1 - r ^ 2) * (1 - R ^ 2)) / (1 + r * R) ^ 2
          ≤ ((1 - r ^ 2) * (1 - R ^ 2)) / ‖1 - starRingEnd ℂ wₖ * w₀‖ ^ 2 :=
            div_le_div_of_nonneg_left hnum0 hden2_pos hden_sq_le
        _ ≤ ((1 - ‖w₀‖ ^ 2) * (1 - ‖wₖ‖ ^ 2)) / ‖1 - starRingEnd ℂ wₖ * w₀‖ ^ 2 :=
            div_le_div_of_nonneg_right hnum_ge (le_of_lt hden2_pos)
    linarith
  nlinarith

/-- Zero-count bound from Blaschke product:
if `0 < κ < 1` and `exp(-A) ≤ κ^N`, then `(N : ℝ) ≤ A / log(1 / κ)`. -/
theorem blaschke_zero_count_bound {κ A : ℝ} {N : ℕ}
    (hκ0 : 0 < κ) (hκ1 : κ < 1)
    (hbound : Real.exp (-A) ≤ κ ^ N) :
    (N : ℝ) ≤ A / Real.log (1 / κ) := by
  have h1κ : 1 < 1 / κ := (one_lt_div hκ0).mpr hκ1
  have hlog_pos : 0 < Real.log (1 / κ) := Real.log_pos h1κ
  have hlog : Real.log (Real.exp (-A)) ≤ Real.log (κ ^ N) :=
    Real.log_le_log (Real.exp_pos _) hbound
  rw [Real.log_exp, Real.log_pow] at hlog
  have hlog_inv : Real.log (1 / κ) = -Real.log κ := by rw [one_div, Real.log_inv]
  rw [le_div_iff₀ hlog_pos, hlog_inv]
  linarith

/-- Lower bound on each Blaschke factor: for `‖w‖ < 1` and `‖wₖ‖ < 1`,
`‖1 - conj wₖ * w‖ ≤ 2`, so `(1/2) ‖w - wₖ‖ ≤ ‖(w - wₖ) / (1 - conj wₖ * w)‖`. -/
theorem blaschke_factor_lower_bound {w wₖ : ℂ} (hw : ‖w‖ < 1) (hwₖ : ‖wₖ‖ < 1) :
    (1 / 2) * ‖w - wₖ‖ ≤ ‖(w - wₖ) / (1 - starRingEnd ℂ wₖ * w)‖ := by
  have hden_pos : 0 < ‖1 - starRingEnd ℂ wₖ * w‖ := blaschke_denom_pos hwₖ hw
  have hden_le : ‖1 - starRingEnd ℂ wₖ * w‖ ≤ 2 := by
    calc ‖1 - starRingEnd ℂ wₖ * w‖
        ≤ ‖(1 : ℂ)‖ + ‖starRingEnd ℂ wₖ * w‖ := norm_sub_le _ _
      _ = 1 + ‖wₖ‖ * ‖w‖ := by rw [norm_one, norm_mul, Complex.norm_conj]
      _ ≤ 1 + 1 * 1 := by
          have := mul_le_mul (le_of_lt hwₖ) (le_of_lt hw) (norm_nonneg _) zero_le_one
          linarith
      _ = 2 := by norm_num
  rw [norm_div, le_div_iff₀ hden_pos]
  nlinarith [norm_nonneg (w - wₖ)]

#print axioms pole_clearing_factor_le
#print axioms blaschke_norm_sq_identity
#print axioms blaschke_factor_le
#print axioms blaschke_zero_count_bound
#print axioms blaschke_factor_lower_bound

end BlaschkeZeroCount
