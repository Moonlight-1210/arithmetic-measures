import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-!
# Global conjugate equidistribution across archimedean and finite places (Proposition 10.4)

Formalizes the core energy-comparison and finite-place Berkovich concentration
inequalities of Proposition 10.4 (`prop:global-equi`) in *Arithmetic measures
under logarithmic constraints: rigidity, exposed faces and the trace problem*:
- The exact balayage energy comparison identity (10.4):
  `-I(ν - σ) + (I(σ) + 2 H) = (I(ν) + 2 H + 2 B) - 2 (I(ν) - I(ν, σ) + B) ≤ E_ν`.
- Simultaneous extraction of `-I(ν - σ) ≤ E_ν` and `log|disc P| / d^2 ≤ E_ν`.
- The finite-place chordal-ball concentration bound: if `m` of the `d` roots lie
  in a `p`-adic chordal ball of radius `0 < ρ < 1`, then
  `m (m - 1) log(1 / ρ) ≤ log |disc P|`, yielding
  `m / d ≤ 1 / d + √(log |disc P| / (d^2 log(1 / ρ)))`.
-/

namespace GlobalEquidistribution

open Real

/-- Exact balayage energy comparison identity (10.4):
with `-I(ν - σ) = 2 I(ν, σ) - I(ν) - I(σ)`, we have
`-I(ν - σ) + (I(σ) + 2 H) = (I(ν) + 2 H + 2 B) - 2 (I(ν) - I(ν, σ) + B)`. -/
theorem balayage_energy_identity (Iν Iσ Iνσ H B : ℝ) :
    (2 * Iνσ - Iν - Iσ) + (Iσ + 2 * H) =
      (Iν + 2 * H + 2 * B) - 2 * (Iν - Iνσ + B) := by
  ring

/-- Balayage energy bound (10.4): when `-I(ν - σ) ≥ 0`, `I(σ) + 2 H ≥ disc_norm ≥ 0`,
and `I(ν) - I(ν, σ) + B ≥ 0`, both `-I(ν - σ)` and `disc_norm` are bounded by
`E_ν = I(ν) + 2 H + 2 B`. -/
theorem balayage_energy_bounds {Iν Iσ Iνσ H B disc_norm : ℝ}
    (hNegDef : 0 ≤ 2 * Iνσ - Iν - Iσ)
    (hDisc : disc_norm ≤ Iσ + 2 * H)
    (hDisc0 : 0 ≤ disc_norm)
    (hBal : 0 ≤ Iν - Iνσ + B) :
    (2 * Iνσ - Iν - Iσ) + disc_norm ≤ Iν + 2 * H + 2 * B ∧
    (2 * Iνσ - Iν - Iσ) ≤ Iν + 2 * H + 2 * B ∧
    disc_norm ≤ Iν + 2 * H + 2 * B := by
  have hid := balayage_energy_identity Iν Iσ Iνσ H B
  refine ⟨?_, ?_, ?_⟩ <;> linarith

/-- Finite-place Berkovich Gauss-point concentration bound (Proposition 10.4):
if `m` roots out of `d ≥ 1` lie in a `p`-adic chordal ball of radius `0 < ρ < 1`
so that `m * (m - 1) * log(1 / ρ) ≤ logDisc` (with `logDisc ≥ 0`), then
`m / d ≤ 1 / d + √(logDisc / (d^2 * log(1 / ρ)))`. -/
theorem chordal_ball_root_proportion {m d : ℕ} {ρ logDisc : ℝ}
    (hd : 0 < d) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hD0 : 0 ≤ logDisc)
    (hPair : (m : ℝ) * ((m : ℝ) - 1) * log (1 / ρ) ≤ logDisc) :
    (m : ℝ) / (d : ℝ) ≤ 1 / (d : ℝ) + √(logDisc / ((d : ℝ) ^ 2 * log (1 / ρ))) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hlog_pos : 0 < log (1 / ρ) := log_pos ((one_lt_div hρ0).mpr hρ1)
  have hden_pos : 0 < (d : ℝ) ^ 2 * log (1 / ρ) := by positivity
  by_cases hm1 : m ≤ 1
  · have hm_le : (m : ℝ) ≤ 1 := by exact_mod_cast hm1
    have h1 : (m : ℝ) / (d : ℝ) ≤ 1 / (d : ℝ) :=
      div_le_div_of_nonneg_right hm_le (le_of_lt hd_pos)
    linarith [sqrt_nonneg (logDisc / ((d : ℝ) ^ 2 * log (1 / ρ)))]
  · push Not at hm1
    have hm_ge : (1 : ℝ) ≤ (m : ℝ) := by
      have : 1 ≤ m := by omega
      exact_mod_cast this
    have hdiff_nonneg : 0 ≤ ((m : ℝ) - 1) / (d : ℝ) :=
      div_nonneg (by linarith) (le_of_lt hd_pos)
    have hsq_le : (((m : ℝ) - 1) / (d : ℝ)) ^ 2 ≤ logDisc / ((d : ℝ) ^ 2 * log (1 / ρ)) := by
      have h1 : ((m : ℝ) - 1) ^ 2 * log (1 / ρ) ≤ logDisc := by
        have hm_sq : ((m : ℝ) - 1) ^ 2 ≤ (m : ℝ) * ((m : ℝ) - 1) := by nlinarith
        nlinarith
      rw [div_pow, le_div_iff₀ hden_pos]
      have hmul : ((m : ℝ) - 1) ^ 2 / (d : ℝ) ^ 2 * ((d : ℝ) ^ 2 * log (1 / ρ)) =
          ((m : ℝ) - 1) ^ 2 * log (1 / ρ) := by
        field_simp [ne_of_gt hd_pos]
      linarith
    have hrhs_sq : (√(logDisc / ((d : ℝ) ^ 2 * log (1 / ρ)))) ^ 2 =
        logDisc / ((d : ℝ) ^ 2 * log (1 / ρ)) :=
      sq_sqrt (div_nonneg hD0 (le_of_lt hden_pos))
    have hle_sqrt : ((m : ℝ) - 1) / (d : ℝ) ≤ √(logDisc / ((d : ℝ) ^ 2 * log (1 / ρ))) := by
      nlinarith [sqrt_nonneg (logDisc / ((d : ℝ) ^ 2 * log (1 / ρ)))]
    have hsplit : (m : ℝ) / (d : ℝ) = 1 / (d : ℝ) + ((m : ℝ) - 1) / (d : ℝ) := by
      ring
    linarith

#print axioms balayage_energy_identity
#print axioms balayage_energy_bounds
#print axioms chordal_ball_root_proportion

end GlobalEquidistribution
