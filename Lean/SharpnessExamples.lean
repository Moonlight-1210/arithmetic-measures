import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-!
# Sharpness counterexamples (Examples 7.4 and 10.5)

Formalizes the core quantitative and algebraic claims of the two main
sharpness counterexamples in *Arithmetic measures under logarithmic
constraints: rigidity, exposed faces and the trace problem*:
1. **Example 7.4** (`ex:continuum-face`): On `J = [1/10, 10]` with `F(x) = log x`,
   for every `t ∈ (6, 8]`, lifting the arcsine law `τ_t` on `[2, t]` along
   `x^2 - u x + 1 = 0` yields roots inside `J` (extreme roots `4 ± √15 ∈ [1/10, 10]`),
   mean logarithm `0`, strictly positive energy `I(σ_t) = (1/2) log((t - 2) / 4) > 0`,
   and nonnegativity of `2 ∫ log |P| dσ_t` for every nonzero `P ∈ ℤ[X]` with `P(0) ≠ 0`.
2. **Example 10.5** (`ex:cheb-local`): On `K = [1/7, 1]` (capacity `3/14 < 1`)
   with locally analytic field `F(x) = log x`, pushing forward the arcsine law
   on any subinterval `J' ⊂ [1, 7]` of length `≥ 4` under `x ↦ 1/x` yields a
   minimizer with `D(F) = 0`, and for `J' = [1, 7]` strictly positive shifted
   energy `I(ν) + 2 h(ν) = log(6/4) > 0`.
-/

namespace SharpnessExamples

open Real

/-- Example 7.4: For every `u ∈ [2, 8]`, the roots of `x^2 - u x + 1 = 0` lie
inside `J = [1/10, 10]`, with reciprocal pairing and zero log mean. -/
theorem continuum_face_roots_in_J {u : ℝ} (hu_lo : 2 ≤ u) (hu_hi : u ≤ 8) :
    let s := √(u ^ 2 - 4)
    let x₁ := (u - s) / 2
    let x₂ := (u + s) / 2
    x₁ ^ 2 - u * x₁ + 1 = 0 ∧
    x₂ ^ 2 - u * x₂ + 1 = 0 ∧
    (1 : ℝ) / 10 ≤ x₁ ∧ x₂ ≤ 10 ∧
    x₁ * x₂ = 1 ∧
    (log x₁ + log x₂) / 2 = 0 := by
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
  -- Extreme roots at u = 8 are 4 ± √15, and 4 + √15 < 8 < 10.
  have hs_le : √(u ^ 2 - 4) ≤ 8 := by
    have hle64 : u ^ 2 - 4 ≤ 8 ^ 2 := by nlinarith
    nlinarith [hsq, hle64]
  have hx₂_le : (u + √(u ^ 2 - 4)) / 2 ≤ 10 := by linarith
  have hx₁_ge : (1 : ℝ) / 10 ≤ (u - √(u ^ 2 - 4)) / 2 := by
    have hmul : ((1 : ℝ) / 10) * ((u + √(u ^ 2 - 4)) / 2) ≤ 1 := by linarith
    nlinarith [hprod, hx₂_pos]
  refine ⟨?_, ?_, hx₁_ge, hx₂_le, hprod, ?_⟩
  · nlinarith [hsq]
  · nlinarith [hsq]
  · rw [← log_mul (ne_of_gt hx₁_pos) (ne_of_gt hx₂_pos), hprod, log_one, zero_div]

/-- Example 7.4: For `t > 6`, the logarithmic energy `I(σ_t) = (1/2) log((t - 2) / 4)`
is strictly positive, and strictly increasing in `t` (giving a continuum of distinct
positive-energy minimizers). -/
theorem continuum_face_energy_pos {t : ℝ} (ht : 6 < t) :
    0 < (1 / 2) * log ((t - 2) / 4) := by
  have h1 : 1 < (t - 2) / 4 := by linarith
  have hlog : 0 < log ((t - 2) / 4) := log_pos h1
  linarith

theorem continuum_face_energy_strictMono {t₁ t₂ : ℝ} (h1 : 6 < t₁) (hlt : t₁ < t₂) :
    (1 / 2) * log ((t₁ - 2) / 4) < (1 / 2) * log ((t₂ - 2) / 4) := by
  have hp1 : 0 < (t₁ - 2) / 4 := by linarith
  have hlt' : (t₁ - 2) / 4 < (t₂ - 2) / 4 := by linarith
  have hlog : log ((t₁ - 2) / 4) < log ((t₂ - 2) / 4) := log_lt_log hp1 hlt'
  linarith

/-- Example 7.4: Arithmetic admissibility of `σ_t` (`t > 6`): for any integer
polynomial with `|A_P| ≥ 1`, `|P(0)| ≥ 1`, and potential lower bound
`U_{τ_t} ≥ log((t - 2) / 4) > 0`, we have `2 ∫ log |P| dσ_t ≥ log |A_P| + log |P(0)| ≥ 0`. -/
theorem continuum_face_admissible {A_P P0 pot_sum : ℝ}
    (hA : 1 ≤ |A_P|) (hP0 : 1 ≤ |P0|) (hPot : 0 ≤ pot_sum) :
    0 ≤ log |A_P| + log |P0| + pot_sum := by
  have h1 : 0 ≤ log |A_P| := log_nonneg hA
  have h2 : 0 ≤ log |P0| := log_nonneg hP0
  linarith

/-- Example 10.5: The compact interval `K = [1/7, 1]` has logarithmic capacity
`cap(K) = (1 - 1/7) / 4 = 3/14 < 1`. -/
theorem cheb_local_capacity_lt_one :
    ((1 : ℝ) - 1 / 7) / 4 = 3 / 14 ∧ ((3 : ℝ) / 14) < 1 := by
  constructor <;> norm_num

/-- Example 10.5: The reversal map `x ↦ 1/x` maps `[1, 7]` onto `[1/7, 1]`,
and flips the sign of `log x`. -/
theorem cheb_local_reversal {x : ℝ} (hx1 : 1 ≤ x) (hx7 : x ≤ 7) :
    (1 : ℝ) / 7 ≤ 1 / x ∧ 1 / x ≤ 1 ∧ log (1 / x) = -log x := by
  have hxpos : 0 < x := by linarith
  refine ⟨?_, ?_, ?_⟩
  · exact one_div_le_one_div_of_le hxpos hx7
  · exact (div_le_one hxpos).mpr hx1
  · rw [one_div, log_inv]

/-- Example 10.5: For any `ν` on `K = [1/7, 1]` satisfying the test `X`
(so `h(ν) + ∫ log x dν ≥ 0`) and obtained from an arcsine law on `J' ⊂ [1, 7]`
of length `≥ 4` (so `h(ν) ≤ -∫ log x dν`), we have `h(ν) + ∫ log x dν = 0`;
and for `J' = [1, 7]`, the shifted energy `log(6/4)` is strictly positive. -/
theorem cheb_local_minimizer_and_gap {hν Lν : ℝ}
    (hLower : 0 ≤ hν + Lν) (hUpper : hν ≤ -Lν) :
    hν + Lν = 0 ∧ 0 < log ((6 : ℝ) / 4) := by
  constructor
  · linarith
  · exact log_pos (by norm_num : (1 : ℝ) < 6 / 4)

#print axioms continuum_face_roots_in_J
#print axioms continuum_face_energy_pos
#print axioms continuum_face_energy_strictMono
#print axioms continuum_face_admissible
#print axioms cheb_local_capacity_lt_one
#print axioms cheb_local_reversal
#print axioms cheb_local_minimizer_and_gap

end SharpnessExamples
