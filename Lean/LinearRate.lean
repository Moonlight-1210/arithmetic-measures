import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-!
# Linear Energy Rate when `λ₀ < λ` (Proposition 3.3 & Lemma 3.2 core)

Formalizes Proposition 3.3 (`prop:linear-rate`) and the key denominator
estimate of Lemma 3.2 (`lem:chart-smooth`) of
*Arithmetic measures under logarithmic constraints: rigidity, exposed faces
and the trace problem*:
- `chart_smoothing_denom_bound`: for `s : ℝ` and `y ≥ 0`,
  `log(s² + (1 + y)²) ≤ log(1 + s²) + 2 y`.
- `convex_mix_energy_nonneg`: for `E = I(μ) > 0`, `I_ν : ℝ`,
  `t = E / (E + 1 + |I_ν|) ∈ (0, 1)`, and `-I(μ - ν) ≥ 0`, the convex
  combination `(1 - t) μ + t ν` has nonnegative energy.
- `linear_energy_rate`: if `λ ≤ (1 - t)(λ + δ) + t(λ - γ)` with `γ > 0`,
  `δ ≥ 0`, and `0 < E ≤ E_max`, then `E ≤ ((E_max + 1 + |I_ν|) / γ) * δ`.
- `linear_rate_midpoint_bound`: if `μ_F` has zero energy and the midpoint
  `(μ + μ_F) / 2` satisfies `I((μ + μ_F) / 2) ≤ C δ`, then
  `-I(μ - μ_F) ≤ 4 C δ` and hence `√(-I(μ - μ_F)) ≤ 2 √C √δ`.
-/

namespace LinearRate

open Real

/-- Denominator estimate in Lemma 3.2 (`lem:chart-smooth`):
`log(s² + (1 + y)²) ≤ log(1 + s²) + 2 y` for all `s : ℝ` and `y ≥ 0`. -/
theorem chart_smoothing_denom_bound (s : ℝ) {y : ℝ} (hy : 0 ≤ y) :
    Real.log (s ^ 2 + (1 + y) ^ 2) ≤ Real.log (1 + s ^ 2) + 2 * y := by
  have h1s : 0 < 1 + s ^ 2 := by positivity
  have hnum : 0 < s ^ 2 + (1 + y) ^ 2 := by positivity
  have hratio : (s ^ 2 + (1 + y) ^ 2) / (1 + s ^ 2) ≤ (1 + y) ^ 2 := by
    rw [div_le_iff₀ h1s]
    have hy1 : 1 ≤ (1 + y) ^ 2 := by nlinarith
    nlinarith [sq_nonneg s]
  have hexp : (1 + y) ^ 2 ≤ Real.exp (2 * y) := by
    have h1 : 1 + y ≤ Real.exp y := by linarith [Real.add_one_le_exp y]
    have h2 : (1 + y) ^ 2 ≤ (Real.exp y) ^ 2 := by
      nlinarith [Real.exp_pos y]
    calc (1 + y) ^ 2 ≤ (Real.exp y) ^ 2 := h2
      _ = Real.exp (2 * y) := by rw [sq, ← Real.exp_add]; ring_nf
  have hle : s ^ 2 + (1 + y) ^ 2 ≤ (1 + s ^ 2) * Real.exp (2 * y) := by
    have := le_trans hratio hexp
    rwa [div_le_iff₀ h1s, mul_comm] at this
  calc Real.log (s ^ 2 + (1 + y) ^ 2)
      ≤ Real.log ((1 + s ^ 2) * Real.exp (2 * y)) := Real.log_le_log hnum hle
    _ = Real.log (1 + s ^ 2) + Real.log (Real.exp (2 * y)) :=
        Real.log_mul (ne_of_gt h1s) (ne_of_gt (Real.exp_pos _))
    _ = Real.log (1 + s ^ 2) + 2 * y := by rw [Real.log_exp]

/-- Mixing parameter `t = E / (E + 1 + |I_ν|) ∈ (0, 1)` for `E > 0`, and
nonnegativity of `I((1 - t) μ + t ν)` when `-I(μ - ν) ≥ 0`. -/
theorem convex_mix_energy_nonneg {E I_ν I_diff : ℝ}
    (hE : 0 < E) (hdiff : I_diff ≤ 0) :
    let t := E / (E + 1 + |I_ν|)
    0 < t ∧ t < 1 ∧ 0 ≤ (1 - t) * E + t * I_ν - t * (1 - t) * I_diff := by
  intro t
  have hden : 0 < E + 1 + |I_ν| := by positivity
  have ht_pos : 0 < t := div_pos hE hden
  have ht_lt : t < 1 := by
    rw [div_lt_one hden]
    linarith [abs_nonneg I_ν]
  refine ⟨ht_pos, ht_lt, ?_⟩
  have h1t : 0 < 1 - t := by linarith
  have hquad : 0 ≤ -t * (1 - t) * I_diff := by
    have hmul : 0 ≤ t * (1 - t) := mul_nonneg (le_of_lt ht_pos) (le_of_lt h1t)
    nlinarith
  have hlin : (1 - t) * E + t * I_ν = t * (1 + |I_ν| + I_ν) := by
    have hden0 : E + 1 + |I_ν| ≠ 0 := ne_of_gt hden
    dsimp only [t]
    field_simp
    ring
  have hnonneg_base : 0 ≤ 1 + |I_ν| + I_ν := by linarith [neg_abs_le I_ν]
  have hlin_nonneg : 0 ≤ t * (1 + |I_ν| + I_ν) := mul_nonneg (le_of_lt ht_pos) hnonneg_base
  linarith

/-- Proposition 3.3 (`prop:linear-rate`) linear energy bound:
if `E = I(μ) ∈ (0, E_max]` and `(1 - t)(λ + δ) + t(λ - γ) ≥ λ` for
`t = E / (E + 1 + |I_ν|)` with `γ > 0`, `δ ≥ 0`, then
`E ≤ ((E_max + 1 + |I_ν|) / γ) * δ`. -/
theorem linear_energy_rate {E E_max I_ν lam δ γ : ℝ}
    (hE : 0 < E) (hEmax : E ≤ E_max) (hδ : 0 ≤ δ) (hγ : 0 < γ)
    (hmean : lam ≤ (1 - E / (E + 1 + |I_ν|)) * (lam + δ) +
      (E / (E + 1 + |I_ν|)) * (lam - γ)) :
    E ≤ ((E_max + 1 + |I_ν|) / γ) * δ := by
  set t := E / (E + 1 + |I_ν|) with ht_def
  have hden : 0 < E + 1 + |I_ν| := by positivity
  have ht_pos : 0 < t := div_pos hE hden
  have ht_lt : t < 1 := by
    rw [ht_def, div_lt_one hden]
    linarith [abs_nonneg I_ν]
  have htγ : t * γ ≤ δ := by nlinarith
  have hE_eq : E = t * (E + 1 + |I_ν|) := by
    rw [ht_def, div_mul_cancel₀ _ (ne_of_gt hden)]
  have ht_le : t ≤ δ / γ := (le_div_iff₀ hγ).mpr htγ
  calc E = t * (E + 1 + |I_ν|) := hE_eq
    _ ≤ (δ / γ) * (E_max + 1 + |I_ν|) := by
        have h1 : E + 1 + |I_ν| ≤ E_max + 1 + |I_ν| := by linarith
        exact mul_le_mul ht_le h1 (le_of_lt hden) (div_nonneg hδ (le_of_lt hγ))
    _ = ((E_max + 1 + |I_ν|) / γ) * δ := by ring

/-- Midpoint energy-distance and `√δ` Wasserstein rate from Proposition 3.3:
if `I(μ) ≥ 0`, `I(μ_F) = 0`, and `I((μ + μ_F)/2) ≤ C δ`, then
`-I(μ - μ_F) ≤ 4 C δ` and `√(-I(μ - μ_F)) ≤ 2 √C √δ`. -/
theorem linear_rate_midpoint_bound {I_μ I_mid I_diff C δ : ℝ}
    (hI_μ : 0 ≤ I_μ) (hC : 0 ≤ C) (_hδ : 0 ≤ δ)
    (hmid_id : -I_diff = 4 * I_mid - 2 * I_μ)
    (hmid_le : I_mid ≤ C * δ) :
    -I_diff ≤ 4 * C * δ ∧ Real.sqrt (-I_diff) ≤ 2 * Real.sqrt C * Real.sqrt δ := by
  have h1 : -I_diff ≤ 4 * C * δ := by linarith
  refine ⟨h1, ?_⟩
  calc Real.sqrt (-I_diff)
      ≤ Real.sqrt (4 * C * δ) := Real.sqrt_le_sqrt h1
    _ = Real.sqrt 4 * Real.sqrt C * Real.sqrt δ := by
        rw [Real.sqrt_mul (by positivity : 0 ≤ 4 * C),
            Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]
    _ = 2 * Real.sqrt C * Real.sqrt δ := by
        have h4 : Real.sqrt 4 = 2 := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        rw [h4]

#print axioms chart_smoothing_denom_bound
#print axioms convex_mix_energy_nonneg
#print axioms linear_energy_rate
#print axioms linear_rate_midpoint_bound

end LinearRate
