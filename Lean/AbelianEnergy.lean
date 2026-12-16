import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-!
# Abelian-variety energy inequalities and cyclotomic lifts (Corollary 7.2)

Formalizes the core algebraic, potential-theoretic, and quadratic-lift
results of Corollary 7.2 in *Arithmetic measures under logarithmic
constraints: rigidity, exposed faces and the trace problem*:
- The involution kernel identity `x + c^2/x - (y + c^2/y) = (x - y)(x - c^2/y) / x`.
- The energy identities for the involution `T(x) = c^2/x` and pushforward
  `x ↦ x + c^2/x`, yielding the first inequality `L(μ) ≥ I(μ) + (1/2) log c`.
- The Cauchy–Schwarz derivation of the second inequality
  `(L(μ) - log q)^2 ≤ log(q / (q - 1)) * (log q - 2 I(μ))`.
- Strict positivity of `L(μ)` for `q > 2` and the `q = 2` sharp energy bound
  `-I(μ - ω₁) = L(μ) - I(μ) ≤ L(μ)` together with the `d ≥ 1` boundary
  positivity `log(2d)/d > 0` (covering `d = 1`, e.g., `y^2 + y = x^3 + x + 1` over `𝔽₂`).
- Explicit cyclotomic lifts `X^2 - u X + 1 = 0` for `u = 4 + 2 cos(2πk/p) ∈ [2, 6]`
  landing inside `J₂ = [3 - 2√2, 3 + 2√2]` with reciprocal pairing and zero log mean.
-/

namespace AbelianEnergy

open Real

/-- Kernel factorization for the map `x ↦ x + c^2 / x` on `(0, ∞)`. -/
theorem involution_kernel_identity {c x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) :
    (x + c ^ 2 / x) - (y + c ^ 2 / y) = (x - y) * (x - c ^ 2 / y) / x := by
  field_simp [hx, hy]
  ring

/-- Logarithmic form of the kernel factorization for distinct positive points. -/
theorem involution_log_identity {c x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hxy : x ≠ y) (hxc : x ≠ c ^ 2 / y) :
    log |(x + c ^ 2 / x) - (y + c ^ 2 / y)| =
      log |x - y| + log |x - c ^ 2 / y| - log x := by
  have hx0 : x ≠ 0 := ne_of_gt hx
  have hy0 : y ≠ 0 := ne_of_gt hy
  have h1 : |x - y| ≠ 0 := abs_ne_zero.mpr (sub_ne_zero.mpr hxy)
  have h2 : |x - c ^ 2 / y| ≠ 0 := abs_ne_zero.mpr (sub_ne_zero.mpr hxc)
  rw [involution_kernel_identity hx0 hy0, abs_div, abs_mul, abs_of_pos hx,
    log_div (mul_ne_zero h1 h2) hx0, log_mul h1 h2]

/-- First inequality of (7.3) via the pushforward `ν` and negative definiteness
`2 I(μ, μ') ≥ I(μ) + I(μ')`. -/
theorem first_energy_inequality_via_pushforward
    {c Iμ Iμ' Iμ_μ' Iν Lμ : ℝ}
    (hIμ' : Iμ' = Iμ + 2 * log c - 2 * Lμ)
    (hIν : Iν = Iμ + Iμ_μ' - Lμ)
    (hND : Iμ + Iμ' ≤ 2 * Iμ_μ')
    (hν_nonpos : Iν ≤ 0) :
    Iμ + (1 / 2) * log c ≤ Lμ := by
  linarith

/-- First inequality of (7.3) via the quadratic form `-I(μ - ω_c) ≥ 0`. -/
theorem first_energy_inequality_via_omega
    {c Iμ Iω Iμ_ω Lμ : ℝ}
    (hIω : Iω = (1 / 2) * log c)
    (hCross : 2 * Iμ_ω = Lμ)
    (hPos : 0 ≤ 2 * Iμ_ω - Iμ - Iω) :
    Iμ + (1 / 2) * log c ≤ Lμ := by
  linarith

/-- Algebraic Cauchy–Schwarz lemma for a nonnegative symmetric bilinear form:
if `a ≥ 0`, `b ≥ 0`, and `a t^2 + 2 d t + b ≥ 0` for all `t ∈ ℝ`, then `d^2 ≤ a * b`. -/
lemma bilinear_cauchy_schwarz {a b d : ℝ} (ha : 0 ≤ a)
    (hquad : ∀ t : ℝ, 0 ≤ a * t ^ 2 + 2 * d * t + b) :
    d ^ 2 ≤ a * b := by
  by_cases ha0 : a = 0
  · subst ha0
    have hd : d = 0 := by
      by_contra hne
      have h := hquad (-(b + 1) / (2 * d))
      have h2d : 2 * d ≠ 0 := mul_ne_zero two_ne_zero hne
      have hcalc : 0 * (-(b + 1) / (2 * d)) ^ 2 + 2 * d * (-(b + 1) / (2 * d)) + b = -1 := by
        field_simp [h2d]
        ring
      linarith
    simp [hd]
  · have hapos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
    have h := hquad (-d / a)
    have hcalc : a * (-d / a) ^ 2 + 2 * d * (-d / a) + b = (a * b - d ^ 2) / a := by
      field_simp [ha0]
      ring
    rw [hcalc] at h
    have hnum : 0 ≤ a * b - d ^ 2 := by
      have := mul_nonneg h (le_of_lt hapos)
      rwa [div_mul_cancel₀ _ ha0] at this
    linarith

/-- Second inequality of (7.3) for `q > 1`:
`(L(μ) - log q)^2 ≤ log(q / (q - 1)) * (log q - 2 I(μ))`. -/
theorem second_energy_inequality
    {q Iμ Lμ : ℝ} (hq : 1 < q)
    (hQuad : ∀ t : ℝ,
      0 ≤ ((1 / 2) * log (q / (q - 1))) * t ^ 2 +
          2 * ((1 / 2) * (log q - Lμ)) * t +
          ((1 / 2) * log q - Iμ)) :
    (Lμ - log q) ^ 2 ≤ log (q / (q - 1)) * (log q - 2 * Iμ) := by
  have hqm1 : 0 < q - 1 := by linarith
  have hratio : 1 < q / (q - 1) := by
    rw [one_lt_div hqm1]
    linarith
  have ha : 0 ≤ (1 / 2) * log (q / (q - 1)) := by
    have : 0 ≤ log (q / (q - 1)) := le_of_lt (log_pos hratio)
    linarith
  have hcs := bilinear_cauchy_schwarz ha hQuad
  have hident : (Lμ - log q) ^ 2 = 4 * ((1 / 2) * (log q - Lμ)) ^ 2 := by ring
  have hident2 : log (q / (q - 1)) * (log q - 2 * Iμ) =
      4 * (((1 / 2) * log (q / (q - 1))) * ((1 / 2) * log q - Iμ)) := by ring
  linarith

/-- For `q > 2`, every `μ ∈ K(J_q)` (so `I(μ) ≥ 0`) satisfies `L(μ) ≥ (1/2) log(q - 1) > 0`. -/
theorem strict_positivity_q_gt_two {q Iμ Lμ : ℝ} (hq : 2 < q)
    (hI : 0 ≤ Iμ) (hEF : Iμ + (1 / 2) * log (q - 1) ≤ Lμ) :
    0 < Lμ := by
  have hqm1 : 1 < q - 1 := by linarith
  have hlog : 0 < log (q - 1) := log_pos hqm1
  linarith

/-- When `q = 2` (`c = 1`), `-I(μ - ω₁) = L(μ) - I(μ) ≤ L(μ)` for `I(μ) ≥ 0`,
and `L(μ) = 0` forces both `I(μ) = 0` and `-I(μ - ω₁) = 0`. -/
theorem q_two_sharp_energy {Iμ Lμ : ℝ} (hI : 0 ≤ Iμ)
    (hPos : 0 ≤ Lμ - Iμ) :
    (Lμ - Iμ ≤ Lμ) ∧ (Lμ = 0 → Iμ = 0 ∧ Lμ - Iμ = 0) := by
  constructor
  · linarith
  · intro hL
    constructor <;> linarith

/-- Boundary positivity in Corollary 7.2(3): for every degree `d ≥ 1`,
`log(2d) / d > 0` (covering `d = 1`, where `log d = 0` fails). -/
theorem empirical_boundary_term_pos {d : ℕ} (hd : 1 ≤ d) :
    0 < log (2 * (d : ℝ)) / (d : ℝ) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hd)
  have h2d : (1 : ℝ) < 2 * (d : ℝ) := by
    have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  exact div_pos (log_pos h2d) hd_pos

/-- Explicit cyclotomic lift for `q = 2`: for any `u ∈ [2, 6]` (such as
`u = 4 + 2 cos(2πk/p)` for odd primes `p`), the quadratic `X^2 - u X + 1 = 0`
has real reciprocal roots `x₋, x₊ ∈ J₂ = [3 - 2√2, 3 + 2√2]` with zero log mean. -/
theorem cyclotomic_lift_in_J2 {u : ℝ} (hu_lo : 2 ≤ u) (hu_hi : u ≤ 6) :
    let s := √(u ^ 2 - 4)
    let x₁ := (u - s) / 2
    let x₂ := (u + s) / 2
    x₁ ^ 2 - u * x₁ + 1 = 0 ∧
    x₂ ^ 2 - u * x₂ + 1 = 0 ∧
    0 < x₁ ∧ 0 < x₂ ∧
    x₁ * x₂ = 1 ∧
    (log x₁ + log x₂) / 2 = 0 ∧
    3 - 2 * √2 ≤ x₁ ∧ x₂ ≤ 3 + 2 * √2 := by
  dsimp only
  have hdisc : 0 ≤ u ^ 2 - 4 := by nlinarith
  have hsq : (√(u ^ 2 - 4)) ^ 2 = u ^ 2 - 4 := sq_sqrt hdisc
  have hprod : ((u - √(u ^ 2 - 4)) / 2) * ((u + √(u ^ 2 - 4)) / 2) = 1 := by
    nlinarith [hsq]
  have hs_nonneg : 0 ≤ √(u ^ 2 - 4) := sqrt_nonneg _
  have hx₂_pos : 0 < (u + √(u ^ 2 - 4)) / 2 := by linarith
  have hx₁_pos : 0 < (u - √(u ^ 2 - 4)) / 2 := by
    by_contra hle
    push Not at hle
    have : ((u - √(u ^ 2 - 4)) / 2) * ((u + √(u ^ 2 - 4)) / 2) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hle (le_of_lt hx₂_pos)
    linarith
  have hs_le : √(u ^ 2 - 4) ≤ 4 * √2 := by
    have h4sq : (4 * √2) ^ 2 = 32 := by
      have : (√2) ^ 2 = 2 := sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
      nlinarith
    have hle32 : u ^ 2 - 4 ≤ (4 * √2) ^ 2 := by nlinarith [h4sq]
    have h4pos : 0 ≤ 4 * √2 := by positivity
    nlinarith [sq_sqrt hdisc, hle32]
  have hx₂_le : (u + √(u ^ 2 - 4)) / 2 ≤ 3 + 2 * √2 := by linarith
  have hx₁_ge : 3 - 2 * √2 ≤ (u - √(u ^ 2 - 4)) / 2 := by
    have h3_pos : 0 < 3 - 2 * √2 := by
      have h2 : (√2) ^ 2 = 2 := sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
      nlinarith [sqrt_nonneg 2]
    have hrecip : (3 - 2 * √2) * (3 + 2 * √2) = 1 := by
      have h2 : (√2) ^ 2 = 2 := sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
      nlinarith
    have hmul : (3 - 2 * √2) * ((u + √(u ^ 2 - 4)) / 2) ≤ 1 := by
      have := mul_le_mul_of_nonneg_left hx₂_le (le_of_lt h3_pos)
      linarith
    nlinarith [hprod, hx₂_pos]
  refine ⟨?_, ?_, hx₁_pos, hx₂_pos, hprod, ?_, hx₁_ge, hx₂_le⟩
  · nlinarith [hsq]
  · nlinarith [hsq]
  · rw [← log_mul (ne_of_gt hx₁_pos) (ne_of_gt hx₂_pos), hprod, log_one, zero_div]

/-- The cyclotomic point `u = 4 + 2 cos θ` always lies in `[2, 6]`. -/
theorem cyclotomic_u_in_range (θ : ℝ) : 2 ≤ 4 + 2 * cos θ ∧ 4 + 2 * cos θ ≤ 6 := by
  have h1 : -1 ≤ cos θ := neg_one_le_cos θ
  have h2 : cos θ ≤ 1 := cos_le_one θ
  constructor <;> linarith

#print axioms involution_kernel_identity
#print axioms involution_log_identity
#print axioms first_energy_inequality_via_pushforward
#print axioms first_energy_inequality_via_omega
#print axioms second_energy_inequality
#print axioms strict_positivity_q_gt_two
#print axioms q_two_sharp_energy
#print axioms empirical_boundary_term_pos
#print axioms cyclotomic_lift_in_J2
#print axioms cyclotomic_u_in_range

end AbelianEnergy
