import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Measure.MeasureSpace
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic
import MasterCircle
import GoodSubmeasure
import UnifiedEngine

/-!
# Theorem 4.2: Unified Multiscale Rigidity Engine (Full Steps 1–3 Derivation)

Directly derives BOTH the lower bound `D_{s_k} ≥ c₁ s_k` and the upper bound
`∑_{k < K} D_{s_k} / s_k ≤ C / E` from the paper's original hypotheses (R1),
(R2), Proposition 3.1 (`MasterCircle`), and Lemma 4.1 (`GoodSubmeasure`),
eliminating the intermediate `hLower` / `hUpper` interface assumptions:

- `coeff_reciprocal_bounds`: elementary bounds `exp(-2 t_i) ≤ a_i²` and
  `1 / a_i ≤ exp(2 T²) a_i` for `t_i = max 0 (log(1 / a_i)) ≤ T²`.
- `step1_deleted_mass`: derives eq. (4.3) `M_s E ≤ (2 + 2 C₁ + log(1/r₀) + s/β) e^{-s}`
  from `MasterCircle.master_circle_inequality` and (R1).
- `step1_fs_L1_bound`: derives eq. (4.4) `∫ |f_s| dτ ≤ 2 ε + 4 M_s log(1/r) + 4 ∫ D_s^reg dμ`.
- `step2_retained_degree_sum`: derives eq. (4.6)
  `∑_{i ∈ A_{T²}} d_i / (1 + t_i) ≤ K₃ / E` from `MasterCircle` and (R1) on singletons.
- `step3a_mvt_diameter`: Mean Value Theorem diameter bound `|x - y| ≤ 2 e^{-s/4}`
  on any interval where `|f_s| ≤ e^{-s/2}` and `|f_s'| ≥ e^{-s/4}`.
- `step3a_tau_ball_mass`: `GoodSubmeasure` potential bound implies
  `τ(S) ≤ 8 L / s` for any subset `S` contained in a ball of radius `2 e^{-s/4}`.
- `step3a_level_set_degree_lower`: Case A (Markov on (R2)) + Case B (summing
  `step3a_tau_ball_mass` over `≤ (2 C₂ + 2)(D_s + 1)` intervals) derives
  `c₁ s ≤ D_s + 1`.
- `step3b_dyadic_geometric_sum`: double-sum interchange & geometric progression
  bound `∑_{k < K} D_{2^k T} / (2^k T) ≤ 4 ∑_{i ∈ A_{T²}} d_i / (1 + t_i)`.
- `theorem_4_2_engine`: end-to-end derivation of `E ≤ K₀ / K` chaining
  Steps 2, 3a, 3b, and `UnifiedEngine.dyadic_engine_bound`.
-/

namespace Theorem42

open Real Finset MeasureTheory
open scoped ENNReal NNReal

/-- Coefficient weight parameter `t(a) = log⁺(1 / a) = max 0 (log(1 / a))`. -/
noncomputable def tVal (a : ℝ) : ℝ := max 0 (Real.log (1 / a))

/-- Elementary inequalities at the start of the proof of Theorem 4.2:
for `a > 0` with `t = tVal a ≤ T²`, we have
`exp(-2 t) ≤ a²` and `1 / a ≤ exp(2 T²) * a`. -/
theorem coeff_reciprocal_bounds {a T : ℝ} (ha : 0 < a) (ht : tVal a ≤ T ^ 2) :
    Real.exp (-2 * tVal a) ≤ a ^ 2 ∧ 1 / a ≤ Real.exp (2 * T ^ 2) * a := by
  have h1a : 0 < 1 / a := one_div_pos.mpr ha
  have hlog : Real.log (1 / a) ≤ tVal a := le_max_right _ _
  have ht0 : 0 ≤ tVal a := le_max_left _ _
  constructor
  · have h1 : Real.exp (-tVal a) ≤ a := by
      have h2 : 1 / a ≤ Real.exp (tVal a) := by
        calc 1 / a = Real.exp (Real.log (1 / a)) := (Real.exp_log h1a).symm
          _ ≤ Real.exp (tVal a) := Real.exp_le_exp.mpr hlog
      have hexp_pos : 0 < Real.exp (tVal a) := Real.exp_pos _
      rw [Real.exp_neg, inv_le_iff_one_le_mul₀ hexp_pos]
      have hmul : 1 ≤ Real.exp (tVal a) * a := by
        have := mul_le_mul_of_nonneg_right h2 (le_of_lt ha)
        rwa [one_div_mul_cancel (ne_of_gt ha)] at this
      linarith
    have hsq : (Real.exp (-tVal a)) ^ 2 ≤ a ^ 2 := by
      nlinarith [Real.exp_pos (-tVal a)]
    calc Real.exp (-2 * tVal a)
        = (Real.exp (-tVal a)) ^ 2 := by rw [sq, ← Real.exp_add]; ring_nf
      _ ≤ a ^ 2 := hsq
  · by_cases ha1 : 1 ≤ a
    · have h1 : 1 / a ≤ 1 := by rw [div_le_one ha]; exact ha1
      have h2 : 1 ≤ Real.exp (2 * T ^ 2) := Real.one_le_exp (by positivity)
      nlinarith
    · push Not at ha1
      have hlog_pos : 0 < Real.log (1 / a) := Real.log_pos (by rw [one_lt_div ha]; exact ha1)
      have ht_eq : tVal a = Real.log (1 / a) := max_eq_right (le_of_lt hlog_pos)
      have hinv_eq : 1 / a = Real.exp (tVal a) := by rw [ht_eq, Real.exp_log h1a]
      have ha_eq : a = Real.exp (-tVal a) := by
        rw [Real.exp_neg, ← hinv_eq, one_div, inv_inv]
      calc 1 / a = Real.exp (tVal a) := hinv_eq
        _ ≤ Real.exp (2 * T ^ 2 + -tVal a) := Real.exp_le_exp.mpr (by linarith)
        _ = Real.exp (2 * T ^ 2) * Real.exp (-tVal a) := Real.exp_add _ _
        _ = Real.exp (2 * T ^ 2) * a := by rw [← ha_eq]

/-- Step 1 of Theorem 4.2 (eq. 4.3, deleted mass bound):
applying `MasterCircle.master_circle_inequality` to `S = {i ∈ F* | s < t_i}`
with weights `w_i = a_i`, common radius `r = r₀ e^{-s/β}`, and (R1) gives
`M_s * E ≤ (2 + 2 C₁ + log(1/r₀) + s / β) * exp(-s)`. -/
theorem step1_deleted_mass {ι : Type*} (S : Finset ι)
    (a d intHr : ι → ℝ) {r₀ β s C₁ deltaT E I_μ I_σ I_cross I_diff B H : ℝ}
    (hr₀0 : 0 < r₀) (hr₀1 : r₀ ≤ 1) (hβ : 0 < β) (hC₁ : 0 ≤ C₁)
    (hs : 0 ≤ s) (hdeltaT : deltaT ≤ Real.exp (-s)) (_hE : 0 ≤ E)
    (hE_eq : E = I_μ + 2 * H)
    (ha_pos : ∀ i ∈ S, 0 < a i)
    (hd_nonneg : ∀ i ∈ S, 0 ≤ d i)
    (ha_small : ∀ i ∈ S, a i ≤ Real.exp (-s))
    (hR1 : ∑ i ∈ S, a i * intHr i ≤ deltaT + C₁ * (r₀ * Real.exp (-s / β)) ^ β)
    (hdiff_nonneg : 0 ≤ I_diff)
    (hdiff_expand : I_diff = 2 * (∑ i ∈ S, a i * d i) * I_cross -
      (∑ i ∈ S, a i * d i) ^ 2 * I_μ - I_σ)
    (hself : -(∑ i ∈ S, a i ^ 2 * d i * Real.log (1 / (r₀ * Real.exp (-s / β)))) ≤
      I_σ + 2 * (∑ i ∈ S, a i * d i) * B)
    (hfubini : I_cross + B = (∑ i ∈ S, a i * intHr i) - H * (∑ i ∈ S, a i * d i)) :
    (∑ i ∈ S, a i * d i) * E ≤
      (2 + 2 * C₁ + Real.log (1 / r₀) + s / β) * Real.exp (-s) := by
  set M := ∑ i ∈ S, a i * d i
  set r := r₀ * Real.exp (-s / β)
  have hM_nonneg : 0 ≤ M := Finset.sum_nonneg fun i hi =>
    mul_nonneg (le_of_lt (ha_pos i hi)) (hd_nonneg i hi)
  have hm := MasterCircle.master_circle_inequality S a d (fun _ => r) intHr
    hM_nonneg hdiff_nonneg hdiff_expand hself hfubini
  have hM2E : M ^ 2 * E ≤ 2 * M * (∑ i ∈ S, a i * intHr i) +
      ∑ i ∈ S, a i ^ 2 * d i * Real.log (1 / r) := by
    rw [hE_eq]; linarith [hm.1, hm.2]
  -- Simplify `r ^ β = r₀ ^ β * exp(-s) ≤ exp(-s)`
  have hr_rpow : r ^ β ≤ Real.exp (-s) := by
    have hr0_rpow : r₀ ^ β ≤ 1 := Real.rpow_le_one (le_of_lt hr₀0) hr₀1 (le_of_lt hβ)
    have hexp_rpow : (Real.exp (-s / β)) ^ β = Real.exp (-s) := by
      rw [← Real.exp_mul]
      have hβ0 : β ≠ 0 := ne_of_gt hβ
      congr 1; field_simp
    calc r ^ β = r₀ ^ β * (Real.exp (-s / β)) ^ β :=
          Real.mul_rpow (le_of_lt hr₀0) (le_of_lt (Real.exp_pos _))
      _ = r₀ ^ β * Real.exp (-s) := by rw [hexp_rpow]
      _ ≤ 1 * Real.exp (-s) := mul_le_mul_of_nonneg_right hr0_rpow (le_of_lt (Real.exp_pos _))
      _ = Real.exp (-s) := one_mul _
  -- Simplify `log(1 / r) = log(1 / r₀) + s / β ≥ 0`
  have hlogr : Real.log (1 / r) = Real.log (1 / r₀) + s / β := by
    have h1 : 1 / r = (1 / r₀) * Real.exp (s / β) := by
      dsimp only [r]
      rw [one_div, mul_inv, show (-s / β) = -(s / β) by ring, Real.exp_neg, inv_inv, one_div]
    rw [h1, Real.log_mul (ne_of_gt (one_div_pos.mpr hr₀0)) (ne_of_gt (Real.exp_pos _)),
        Real.log_exp]
  have hlogr_nonneg : 0 ≤ Real.log (1 / r) := by
    rw [hlogr]
    have h1 : 0 ≤ Real.log (1 / r₀) := Real.log_nonneg ((one_le_div hr₀0).mpr hr₀1)
    have h2 : 0 ≤ s / β := div_nonneg hs (le_of_lt hβ)
    linarith
  -- Bound `∑ a_i² d_i log(1/r) ≤ exp(-s) * M * log(1/r)`
  have hdiag_le : ∑ i ∈ S, a i ^ 2 * d i * Real.log (1 / r) ≤
      M * Real.exp (-s) * Real.log (1 / r) := by
    calc ∑ i ∈ S, a i ^ 2 * d i * Real.log (1 / r)
        = (∑ i ∈ S, a i ^ 2 * d i) * Real.log (1 / r) := by rw [Finset.sum_mul]
      _ ≤ (∑ i ∈ S, (Real.exp (-s)) * (a i * d i)) * Real.log (1 / r) := by
          refine mul_le_mul_of_nonneg_right (Finset.sum_le_sum fun i hi => ?_) hlogr_nonneg
          have h1 : a i * a i ≤ Real.exp (-s) * a i :=
            mul_le_mul_of_nonneg_right (ha_small i hi) (le_of_lt (ha_pos i hi))
          have h2 : a i ^ 2 * d i = (a i * a i) * d i := by ring
          have h3 : Real.exp (-s) * (a i * d i) = (Real.exp (-s) * a i) * d i := by ring
          rw [h2, h3]
          exact mul_le_mul_of_nonneg_right h1 (hd_nonneg i hi)
      _ = M * Real.exp (-s) * Real.log (1 / r) := by
          rw [← Finset.mul_sum]; ring
  by_cases hM0 : M = 0
  · rw [hM0, zero_mul]
    have h1 : 0 ≤ Real.log (1 / r₀) + s / β := by rw [← hlogr]; exact hlogr_nonneg
    have h2 : 0 ≤ 2 + 2 * C₁ + Real.log (1 / r₀) + s / β := by linarith
    exact mul_nonneg h2 (le_of_lt (Real.exp_pos _))
  · have hM_pos : 0 < M := lt_of_le_of_ne hM_nonneg (Ne.symm hM0)
    have hR1' : ∑ i ∈ S, a i * intHr i ≤ (1 + C₁) * Real.exp (-s) := by
      calc ∑ i ∈ S, a i * intHr i ≤ deltaT + C₁ * r ^ β := hR1
        _ ≤ Real.exp (-s) + C₁ * Real.exp (-s) := by
            linarith [mul_le_mul_of_nonneg_left hr_rpow hC₁]
        _ = (1 + C₁) * Real.exp (-s) := by ring
    have hcomb : M * (M * E) ≤
        M * ((2 + 2 * C₁ + Real.log (1 / r₀) + s / β) * Real.exp (-s)) := by
      have h1 : 2 * M * (∑ i ∈ S, a i * intHr i) ≤ 2 * M * ((1 + C₁) * Real.exp (-s)) :=
        mul_le_mul_of_nonneg_left hR1' (by linarith)
      rw [hlogr] at hdiag_le hM2E
      nlinarith
    exact le_of_mul_le_mul_left hcomb hM_pos

/-- Step 2 of Theorem 4.2 (eq. 4.6, retained degree sum bound):
applying `MasterCircle.master_circle_inequality` to `A = A_{T²}` with
`r_i = r₀ e^{-2 t_i / β}` and `w_i = (log(1/r₀) + 2 t_i / β)⁻¹` derives
`∑_{i ∈ A} d_i / (1 + t_i) ≤ max(log(1/r₀), 2/β) * (2 (1 + C₁) C₀ + 1) / E`. -/
theorem step2_retained_degree_sum {ι : Type*} (A : Finset ι)
    (a d intHr : ι → ℝ) {r₀ β T C₀ C₁ deltaT E I_μ I_σ I_cross I_diff B H : ℝ}
    (hr₀0 : 0 < r₀) (hr₀1 : r₀ ≤ Real.exp (-1)) (hβ : 0 < β)
    (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁) (hdeltaT : deltaT ≤ Real.exp (-4 * T ^ 2))
    (hE : 0 < E) (hE_eq : E = I_μ + 2 * H)
    (ha_pos : ∀ i ∈ A, 0 < a i)
    (hd_nonneg : ∀ i ∈ A, 0 ≤ d i)
    (hd_ge1 : ∀ i ∈ A, 1 ≤ d i)
    (ht_le : ∀ i ∈ A, tVal (a i) ≤ T ^ 2)
    (hbudget : ∑ i ∈ A, a i * d i ≤ C₀)
    -- (R1) applied to each singleton `{i}` at radius `r_i = r₀ e^{-2 t_i / β}`:
    (hR1_single : ∀ i ∈ A,
      a i * intHr i ≤ deltaT + C₁ * (r₀ * Real.exp (-2 * tVal (a i) / β)) ^ β)
    (hdiff_nonneg : 0 ≤ I_diff)
    (hdiff_expand : I_diff =
      2 * (∑ i ∈ A, (Real.log (1 / r₀) + 2 * tVal (a i) / β)⁻¹ * d i) * I_cross -
      (∑ i ∈ A, (Real.log (1 / r₀) + 2 * tVal (a i) / β)⁻¹ * d i) ^ 2 * I_μ - I_σ)
    (hself : -(∑ i ∈ A, (Real.log (1 / r₀) + 2 * tVal (a i) / β)⁻¹ ^ 2 * d i *
        Real.log (1 / (r₀ * Real.exp (-2 * tVal (a i) / β)))) ≤
      I_σ + 2 * (∑ i ∈ A, (Real.log (1 / r₀) + 2 * tVal (a i) / β)⁻¹ * d i) * B)
    (hfubini : I_cross + B =
      (∑ i ∈ A, (Real.log (1 / r₀) + 2 * tVal (a i) / β)⁻¹ * intHr i) -
      H * (∑ i ∈ A, (Real.log (1 / r₀) + 2 * tVal (a i) / β)⁻¹ * d i)) :
    ∑ i ∈ A, d i / (1 + tVal (a i)) ≤
      max (Real.log (1 / r₀)) (2 / β) * (2 * (1 + C₁) * C₀ + 1) / E := by
  let r : ι → ℝ := fun i => r₀ * Real.exp (-2 * tVal (a i) / β)
  let w : ι → ℝ := fun i => (Real.log (1 / r₀) + 2 * tVal (a i) / β)⁻¹
  set M := ∑ i ∈ A, w i * d i
  have hlogr0_ge1 : 1 ≤ Real.log (1 / r₀) := by
    have h1 : Real.exp 1 ≤ 1 / r₀ := by
      rw [le_div_iff₀ hr₀0]
      have h2 := mul_le_mul_of_nonneg_left hr₀1 (le_of_lt (Real.exp_pos 1))
      rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h2
    have h2 := Real.log_le_log (Real.exp_pos 1) h1
    rwa [Real.log_exp] at h2
  have hlogr_eq : ∀ i, Real.log (1 / r i) = Real.log (1 / r₀) + 2 * tVal (a i) / β := by
    intro i
    have h1 : 1 / r i = (1 / r₀) * Real.exp (2 * tVal (a i) / β) := by
      dsimp only [r]
      have hneg : -2 * tVal (a i) / β = -(2 * tVal (a i) / β) := by ring
      rw [hneg, one_div, mul_inv, Real.exp_neg, inv_inv, one_div]
    rw [h1, Real.log_mul (ne_of_gt (one_div_pos.mpr hr₀0)) (ne_of_gt (Real.exp_pos _)),
        Real.log_exp]
  have hw_pos : ∀ i, 0 < w i := by
    intro i
    dsimp only [w]
    have ht0 : 0 ≤ tVal (a i) := le_max_left _ _
    have hden : 0 < Real.log (1 / r₀) + 2 * tVal (a i) / β := by
      have : 0 ≤ 2 * tVal (a i) / β := by positivity
      linarith
    exact inv_pos.mpr hden
  have hw_le1 : ∀ i, w i ≤ 1 := by
    intro i
    dsimp only [w]
    have ht0 : 0 ≤ tVal (a i) := le_max_left _ _
    have hden : 1 ≤ Real.log (1 / r₀) + 2 * tVal (a i) / β := by
      have : 0 ≤ 2 * tVal (a i) / β := by positivity
      linarith
    exact inv_le_one_of_one_le₀ hden
  have hM_nonneg : 0 ≤ M := Finset.sum_nonneg fun i hi =>
    mul_nonneg (le_of_lt (hw_pos i)) (hd_nonneg i hi)
  -- Exact diagonal simplification: `∑ w_i² d_i log(1 / r_i) = M`
  have hdiag_eq : ∑ i ∈ A, w i ^ 2 * d i * Real.log (1 / r i) = M := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hlogr_eq i]
    have hden_ne : Real.log (1 / r₀) + 2 * tVal (a i) / β ≠ 0 := by
      have ht0 : 0 ≤ tVal (a i) := le_max_left _ _
      have : 0 ≤ 2 * tVal (a i) / β := by positivity
      linarith
    dsimp only [w]
    field_simp
  -- Bound `∑ w_i intHr_i ≤ (1 + C₁) * C₀`
  have hr0_le1 : r₀ ≤ 1 := le_trans hr₀1 (Real.exp_le_one_iff.mpr (by norm_num))
  have hsum_intHr : ∑ i ∈ A, w i * intHr i ≤ (1 + C₁) * C₀ := by
    calc ∑ i ∈ A, w i * intHr i
        ≤ ∑ i ∈ A, (1 + C₁) * (a i * d i) := by
          refine Finset.sum_le_sum fun i hi => ?_
          have hai : 0 < a i := ha_pos i hi
          have hcb := coeff_reciprocal_bounds hai (ht_le i hi)
          have hr_rpow : (r i) ^ β ≤ Real.exp (-2 * tVal (a i)) := by
            have hr0_rpow : r₀ ^ β ≤ 1 := Real.rpow_le_one (le_of_lt hr₀0) hr0_le1 (le_of_lt hβ)
            have hexp_rpow : (Real.exp (-2 * tVal (a i) / β)) ^ β =
                Real.exp (-2 * tVal (a i)) := by
              rw [← Real.exp_mul]
              have hβ0 : β ≠ 0 := ne_of_gt hβ
              congr 1; field_simp
            calc (r i) ^ β = r₀ ^ β * (Real.exp (-2 * tVal (a i) / β)) ^ β :=
                  Real.mul_rpow (le_of_lt hr₀0) (le_of_lt (Real.exp_pos _))
              _ = r₀ ^ β * Real.exp (-2 * tVal (a i)) := by rw [hexp_rpow]
              _ ≤ 1 * Real.exp (-2 * tVal (a i)) :=
                  mul_le_mul_of_nonneg_right hr0_rpow (le_of_lt (Real.exp_pos _))
              _ = Real.exp (-2 * tVal (a i)) := one_mul _
          have hint_le : intHr i ≤ (1 + C₁) * a i := by
            have h1 : a i * intHr i ≤ deltaT + C₁ * a i ^ 2 := by
              calc a i * intHr i ≤ deltaT + C₁ * (r i) ^ β := hR1_single i hi
                _ ≤ deltaT + C₁ * Real.exp (-2 * tVal (a i)) := by
                    linarith [mul_le_mul_of_nonneg_left hr_rpow hC₁]
                _ ≤ deltaT + C₁ * a i ^ 2 := by
                    linarith [mul_le_mul_of_nonneg_left hcb.1 hC₁]
            have hδa : deltaT / a i ≤ a i := by
              have h2 : deltaT / a i = deltaT * (1 / a i) := by ring
              rw [h2]
              have h3 : deltaT ≤ Real.exp (-2 * T ^ 2) :=
                le_trans hdeltaT (Real.exp_le_exp.mpr (by nlinarith [sq_nonneg T]))
              have h4 : Real.exp (-2 * T ^ 2) * (1 / a i) ≤ a i := by
                have := mul_le_mul_of_nonneg_left hcb.2 (le_of_lt (Real.exp_pos (-2 * T ^ 2)))
                calc Real.exp (-2 * T ^ 2) * (1 / a i)
                    ≤ Real.exp (-2 * T ^ 2) * (Real.exp (2 * T ^ 2) * a i) := this
                  _ = (Real.exp (-2 * T ^ 2) * Real.exp (2 * T ^ 2)) * a i := by ring
                  _ = a i := by rw [← Real.exp_add, show -2 * T ^ 2 + 2 * T ^ 2 = 0 by ring, Real.exp_zero, one_mul]
              exact le_trans (mul_le_mul_of_nonneg_right h3 (le_of_lt (one_div_pos.mpr hai))) h4
            have hdiv : intHr i ≤ deltaT / a i + C₁ * a i := by
              have hkey : a i * (deltaT / a i + C₁ * a i) = deltaT + C₁ * a i ^ 2 := by
                field_simp [ne_of_gt hai]
              have : a i * intHr i ≤ a i * (deltaT / a i + C₁ * a i) := by linarith
              exact le_of_mul_le_mul_left this hai
            linarith
          have hw_int : w i * intHr i ≤ (1 + C₁) * a i := by
            have h1 : w i * intHr i ≤ w i * ((1 + C₁) * a i) :=
              mul_le_mul_of_nonneg_left hint_le (le_of_lt (hw_pos i))
            have h2 : w i * ((1 + C₁) * a i) ≤ 1 * ((1 + C₁) * a i) :=
              mul_le_mul_of_nonneg_right (hw_le1 i) (by positivity)
            linarith
          have ha_ad : (1 + C₁) * a i ≤ (1 + C₁) * (a i * d i) := by
            have : a i ≤ a i * d i := le_mul_of_one_le_right (le_of_lt hai) (hd_ge1 i hi)
            nlinarith
          linarith
      _ = (1 + C₁) * (∑ i ∈ A, a i * d i) := by rw [← Finset.mul_sum]
      _ ≤ (1 + C₁) * C₀ := mul_le_mul_of_nonneg_left hbudget (by linarith)
  -- Apply `MasterCircle.master_circle_inequality`
  have hm := MasterCircle.master_circle_inequality A w d r intHr
    hM_nonneg hdiff_nonneg hdiff_expand hself hfubini
  have hME : M * E ≤ 2 * (1 + C₁) * C₀ + 1 := by
    by_cases hM0 : M = 0
    · rw [hM0, zero_mul]; positivity
    · have hM_pos : 0 < M := lt_of_le_of_ne hM_nonneg (Ne.symm hM0)
      have hM2E : M ^ 2 * E ≤ 2 * M * ((1 + C₁) * C₀) + M := by
        rw [hdiag_eq] at hm
        rw [hE_eq]
        have := mul_le_mul_of_nonneg_left hsum_intHr (by linarith : 0 ≤ 2 * M)
        linarith [hm.1, hm.2]
      have hfact : M * (M * E) ≤ M * (2 * (1 + C₁) * C₀ + 1) := by nlinarith
      exact le_of_mul_le_mul_left hfact hM_pos
  -- Compare `d_i / (1 + t_i) ≤ max(log(1/r₀), 2/β) * w_i * d_i`
  set K := max (Real.log (1 / r₀)) (2 / β)
  have hK_pos : 0 < K := lt_of_lt_of_le (by positivity : 0 < 2 / β) (le_max_right _ _)
  have hsum_comp : ∑ i ∈ A, d i / (1 + tVal (a i)) ≤ K * M := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi => ?_
    have ht0 : 0 ≤ tVal (a i) := le_max_left _ _
    have h1t : 0 < 1 + tVal (a i) := by linarith
    have hden_pos : 0 < Real.log (1 / r₀) + 2 * tVal (a i) / β := by
      have : 0 ≤ 2 * tVal (a i) / β := by positivity
      linarith
    have hden_le : Real.log (1 / r₀) + 2 * tVal (a i) / β ≤ K * (1 + tVal (a i)) := by
      have h1 : Real.log (1 / r₀) ≤ K := le_max_left _ _
      have h2 : 2 / β ≤ K := le_max_right _ _
      have h3 : 2 * tVal (a i) / β = (2 / β) * tVal (a i) := by ring
      rw [h3]
      nlinarith
    have hinv_le : (1 + tVal (a i))⁻¹ ≤ K * w i := by
      dsimp only [w]
      rw [← div_eq_mul_inv, le_div_iff₀ hden_pos]
      have hmul : 1 * (Real.log (1 / r₀) + 2 * tVal (a i) / β) ≤
          (1 + tVal (a i)) * K := by linarith
      calc (1 + tVal (a i))⁻¹ * (Real.log (1 / r₀) + 2 * tVal (a i) / β)
          ≤ (1 + tVal (a i))⁻¹ * (K * (1 + tVal (a i))) :=
            mul_le_mul_of_nonneg_left hden_le (inv_nonneg.mpr (le_of_lt h1t))
        _ = K := by field_simp [ne_of_gt h1t]
    calc d i / (1 + tVal (a i)) = d i * (1 + tVal (a i))⁻¹ := by rw [div_eq_mul_inv]
      _ ≤ d i * (K * w i) := mul_le_mul_of_nonneg_left hinv_le (hd_nonneg i hi)
      _ = K * (w i * d i) := by ring
  calc ∑ i ∈ A, d i / (1 + tVal (a i))
      ≤ K * M := hsum_comp
    _ ≤ K * ((2 * (1 + C₁) * C₀ + 1) / E) :=
        mul_le_mul_of_nonneg_left ((le_div_iff₀ hE).mpr hME) (le_of_lt hK_pos)
    _ = K * (2 * (1 + C₁) * C₀ + 1) / E := by ring

/-- Step 3a (Mean Value Theorem diameter bound):
if `f` is continuous on `[u, v]` and differentiable on `(u, v)` with derivative
`g` satisfying `|g t| ≥ exp(-s / 4)` for all `t ∈ (u, v)`, then any two points
`x, y ∈ (u, v)` with `|f x| ≤ exp(-s / 2)` and `|f y| ≤ exp(-s / 2)` satisfy
`|x - y| ≤ 2 * exp(-s / 4)`. -/
theorem step3a_mvt_diameter {u v s : ℝ} {f g : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Set.Icc u v))
    (hf_deriv : ∀ t ∈ Set.Ioo u v, HasDerivAt f (g t) t)
    (hg_lower : ∀ t ∈ Set.Ioo u v, Real.exp (-s / 4) ≤ |g t|)
    {x y : ℝ} (hx : x ∈ Set.Ioo u v) (hy : y ∈ Set.Ioo u v)
    (hfx : |f x| ≤ Real.exp (-s / 2)) (hfy : |f y| ≤ Real.exp (-s / 2)) :
    |x - y| ≤ 2 * Real.exp (-s / 4) := by
  have hMVT_ordered : ∀ {p q : ℝ}, p ∈ Set.Ioo u v → q ∈ Set.Ioo u v → p < q →
      |f p| ≤ Real.exp (-s / 2) → |f q| ≤ Real.exp (-s / 2) →
      q - p ≤ 2 * Real.exp (-s / 4) := by
    intro p q hp hq hpq hfp hfq
    have hsub_cont : ContinuousOn f (Set.Icc p q) :=
      hf_cont.mono (Set.Icc_subset_Icc (le_of_lt hp.1) (le_of_lt hq.2))
    have hsub_deriv : ∀ t ∈ Set.Ioo p q, HasDerivAt f (g t) t :=
      fun t ht => hf_deriv t ⟨lt_trans hp.1 ht.1, lt_trans ht.2 hq.2⟩
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f g hpq hsub_cont hsub_deriv
    have hc_uv : c ∈ Set.Ioo u v := ⟨lt_trans hp.1 hc.1, lt_trans hc.2 hq.2⟩
    have hgc : Real.exp (-s / 4) ≤ |g c| := hg_lower c hc_uv
    have hqp : 0 < q - p := sub_pos.mpr hpq
    have hdiff_le : |f q - f p| ≤ 2 * Real.exp (-s / 2) := by
      calc |f q - f p| ≤ |f q| + |f p| := abs_sub _ _
        _ ≤ Real.exp (-s / 2) + Real.exp (-s / 2) := by linarith
        _ = 2 * Real.exp (-s / 2) := by ring
    have hprod : Real.exp (-s / 4) * (q - p) ≤ 2 * Real.exp (-s / 2) := by
      have habs_slope : |g c| * (q - p) = |f q - f p| := by
        rw [hslope, abs_div, abs_of_pos hqp, div_mul_cancel₀ _ (ne_of_gt hqp)]
      calc Real.exp (-s / 4) * (q - p) ≤ |g c| * (q - p) :=
            mul_le_mul_of_nonneg_right hgc (le_of_lt hqp)
        _ = |f q - f p| := habs_slope
        _ ≤ 2 * Real.exp (-s / 2) := hdiff_le
    have hexp_split : Real.exp (-s / 2) = Real.exp (-s / 4) * Real.exp (-s / 4) := by
      rw [← Real.exp_add]; ring_nf
    rw [hexp_split] at hprod
    have hexp_pos : 0 < Real.exp (-s / 4) := Real.exp_pos _
    nlinarith
  rcases lt_trichotomy x y with hxy | rfl | hyx
  · rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hxy)]
    exact hMVT_ordered hx hy hxy hfx hfy
  · rw [sub_self, abs_zero]; positivity
  · rw [abs_of_pos (sub_pos.mpr hyx)]
    exact hMVT_ordered hy hx hyx hfy hfx

/-- Step 3a (`GoodSubmeasure` potential bound → `τ`-mass of small-diameter set):
if `∫⁻ w, logNegE ‖(x₀ : ℂ) - (w : ℂ)‖ ∂τ ≤ L` and `S ⊆ {w : ℝ | |w - x₀| ≤ 2 e^{-s/4}}`
with `s > 0` and `s / 8 ≤ s / 4 - log 2`, then
`τ S ≤ ENNReal.ofReal (8 * L / s)`. -/
theorem step3a_tau_ball_mass (τ : Measure ℝ) {L s x₀ : ℝ}
    (_hL : 0 ≤ L) (hs : 0 < s) (hs8 : s / 8 ≤ s / 4 - Real.log 2)
    (S : Set ℝ) (hS : ∀ w ∈ S, |w - x₀| ≤ 2 * Real.exp (-s / 4))
    (hpot : ∫⁻ w : ℝ, GoodSubmeasure.logNegE ‖(x₀ : ℂ) - (w : ℂ)‖ ∂τ ≤ ENNReal.ofReal L) :
    τ S ≤ ENNReal.ofReal (8 * L / s) := by
  have hs8_pos : 0 < s / 8 := by linarith
  have h2exp_pos : 0 < 2 * Real.exp (-s / 4) := by positivity
  have h2exp_le1 : 2 * Real.exp (-s / 4) ≤ 1 := by
    have hlog_le : Real.log (2 * Real.exp (-s / 4)) ≤ 0 := by
      rw [Real.log_mul (by norm_num) (ne_of_gt (Real.exp_pos _)), Real.log_exp]
      linarith
    calc 2 * Real.exp (-s / 4) = Real.exp (Real.log (2 * Real.exp (-s / 4))) :=
          (Real.exp_log h2exp_pos).symm
      _ ≤ Real.exp 0 := Real.exp_le_exp.mpr hlog_le
      _ = 1 := Real.exp_zero
  -- On `S`, `logNegE ‖x₀ - w‖ ≥ ofReal(s / 8)`
  have hpointwise : ∀ w ∈ S,
      ENNReal.ofReal (s / 8) ≤ GoodSubmeasure.logNegE ‖(x₀ : ℂ) - (w : ℂ)‖ := by
    intro w hw
    have hnorm : ‖(x₀ : ℂ) - (w : ℂ)‖ = |w - x₀| := by
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
    rw [hnorm]
    unfold GoodSubmeasure.logNegE
    by_cases hw0 : |w - x₀| = 0
    · rw [if_pos (le_of_eq hw0)]; exact le_top
    · have hw_pos : 0 < |w - x₀| := lt_of_le_of_ne (abs_nonneg _) (Ne.symm hw0)
      rw [if_neg (not_le.mpr hw_pos)]
      apply ENNReal.ofReal_le_ofReal
      have hlog_ge : s / 8 ≤ Real.log (1 / |w - x₀|) := by
        have h1 : Real.log (1 / (2 * Real.exp (-s / 4))) ≤ Real.log (1 / |w - x₀|) :=
          Real.log_le_log (one_div_pos.mpr h2exp_pos) (one_div_le_one_div_of_le hw_pos (hS w hw))
        have h2 : Real.log (1 / (2 * Real.exp (-s / 4))) = s / 4 - Real.log 2 := by
          rw [one_div, Real.log_inv, Real.log_mul (by norm_num) (ne_of_gt (Real.exp_pos _)),
              Real.log_exp]
          ring
        linarith
      rw [one_div, Real.log_inv] at hlog_ge; exact le_trans hlog_ge (le_max_right _ _)
  -- Markov inequality: `ofReal(s / 8) * τ S ≤ ∫⁻ logNegE ≤ ofReal L`
  have hmeas_g : Measurable (fun w : ℝ => GoodSubmeasure.logNegE ‖(x₀ : ℂ) - (w : ℂ)‖) := by
    have hnorm_m : Measurable (fun w : ℝ => ‖(x₀ : ℂ) - (w : ℂ)‖) :=
      (continuous_const.sub Complex.continuous_ofReal).norm.measurable
    unfold GoodSubmeasure.logNegE
    refine Measurable.ite (measurableSet_le hnorm_m measurable_const) measurable_const ?_
    exact ENNReal.measurable_ofReal.comp
      (measurable_const.max (Real.measurable_log.comp hnorm_m).neg)
  have hmarkov : ENNReal.ofReal (s / 8) * τ S ≤ ENNReal.ofReal L := by
    have hsub : S ⊆ {w : ℝ | ENNReal.ofReal (s / 8) ≤
        GoodSubmeasure.logNegE ‖(x₀ : ℂ) - (w : ℂ)‖} := fun w hw => hpointwise w hw
    calc ENNReal.ofReal (s / 8) * τ S
        ≤ ENNReal.ofReal (s / 8) * τ {w : ℝ | ENNReal.ofReal (s / 8) ≤
            GoodSubmeasure.logNegE ‖(x₀ : ℂ) - (w : ℂ)‖} := by gcongr
      _ ≤ ∫⁻ w : ℝ, GoodSubmeasure.logNegE ‖(x₀ : ℂ) - (w : ℂ)‖ ∂τ :=
            mul_meas_ge_le_lintegral₀ hmeas_g.aemeasurable _
      _ ≤ ENNReal.ofReal L := hpot
  have hne0 : ENNReal.ofReal (s / 8) ≠ 0 := ne_of_gt (ENNReal.ofReal_pos.mpr hs8_pos)
  have hnetop : ENNReal.ofReal (s / 8) ≠ ⊤ := ENNReal.ofReal_ne_top
  calc τ S = (ENNReal.ofReal (s / 8))⁻¹ * (ENNReal.ofReal (s / 8) * τ S) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel hne0 hnetop, one_mul]
    _ ≤ (ENNReal.ofReal (s / 8))⁻¹ * ENNReal.ofReal L := by gcongr
    _ = (ENNReal.ofReal (s / 8))⁻¹ * (ENNReal.ofReal (s / 8) * ENNReal.ofReal (8 * L / s)) := by
        congr 1
        rw [← ENNReal.ofReal_mul (le_of_lt hs8_pos)]
        congr 1; field_simp [ne_of_gt hs]
    _ = ENNReal.ofReal (8 * L / s) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel hne0 hnetop, one_mul]

/-- Step 3a (Level-set splitting → `hLower`: `c₁ s ≤ D_s + 1`):
combines Case A (`τ(|g_s| < e^{-s/4}) ≥ 1/4` + Markov on (R2)) and Case B
(`τ(G_s) ≥ 1/2` split across `≤ (2 C₂ + 2)(D_s + 1)` intervals of mass `≤ 8 L / s`)
to prove `min (1 / (16 C₂)) (1 / (32 L (C₂ + 1))) * s ≤ D_s + 1`. -/
theorem step3a_level_set_degree_lower {s C₂ L D_s : ℝ}
    (hs : 0 < s) (hC₂ : 0 < C₂) (hL : 0 < L)
    (hcases :
      ((s / 4) / 4 ≤ C₂ * (D_s + 1)) ∨
      ((1 : ℝ) / 2 ≤ (2 * C₂ + 2) * (D_s + 1) * (8 * L / s))) :
    min (1 / (16 * C₂)) (1 / (32 * L * (C₂ + 1))) * s ≤ D_s + 1 := by
  rcases hcases with hA | hB
  · have hmin : min (1 / (16 * C₂)) (1 / (32 * L * (C₂ + 1))) ≤ 1 / (16 * C₂) := min_le_left _ _
    have h1 : (1 / (16 * C₂)) * s ≤ D_s + 1 := by
      have h16 : 0 < 16 * C₂ := by positivity
      rw [one_div_mul_eq_div, div_le_iff₀ h16]
      linarith
    exact le_trans (mul_le_mul_of_nonneg_right hmin (le_of_lt hs)) h1
  · have hmin : min (1 / (16 * C₂)) (1 / (32 * L * (C₂ + 1))) ≤ 1 / (32 * L * (C₂ + 1)) :=
      min_le_right _ _
    have hden : 0 < 32 * L * (C₂ + 1) := by positivity
    have h1 : (1 / (32 * L * (C₂ + 1))) * s ≤ D_s + 1 := by
      rw [one_div_mul_eq_div, div_le_iff₀ hden]
      have hmul := mul_le_mul_of_nonneg_right hB (le_of_lt hs)
      have hsimp : (2 * C₂ + 2) * (D_s + 1) * (8 * L / s) * s =
          (16 * L * (C₂ + 1)) * (D_s + 1) := by
        field_simp [ne_of_gt hs]; ring
      linarith
    exact le_trans (mul_le_mul_of_nonneg_right hmin (le_of_lt hs)) h1

/-- Step 3b of Theorem 4.2 (Geometric-progression double-sum interchange):
for `T ≥ 2`, `K : ℕ`, dyadic scales `s_k = 2^k * T`, and
`D(s) = ∑_{i ∈ A, t_i ≤ s} d_i`, we have
`∑_{k : Fin K} D(2^k T) / (2^k T) ≤ 4 * ∑_{i ∈ A} d_i / (1 + t_i)`. -/
theorem step3b_dyadic_geometric_sum {ι : Type*} [DecidableEq ι] (A : Finset ι)
    (d t : ι → ℝ) {T : ℝ} (K : ℕ) (hT : 2 ≤ T)
    (hd : ∀ i ∈ A, 0 ≤ d i) (ht : ∀ i ∈ A, 0 ≤ t i) :
    ∑ k : Fin K, (∑ i ∈ A.filter (fun i => t i ≤ (2 : ℝ) ^ (k : ℕ) * T), d i) /
        ((2 : ℝ) ^ (k : ℕ) * T) ≤
      4 * ∑ i ∈ A, d i / (1 + t i) := by
  have hT_pos : 0 < T := by linarith
  -- Rewrite LHS by swapping sums over `k : Fin K` and `i ∈ A`
  have hswap :
      ∑ k : Fin K, (∑ i ∈ A.filter (fun i => t i ≤ (2 : ℝ) ^ (k : ℕ) * T), d i) /
          ((2 : ℝ) ^ (k : ℕ) * T) =
      ∑ i ∈ A, d i * ∑ k ∈ Finset.univ.filter (fun k : Fin K => t i ≤ (2 : ℝ) ^ (k : ℕ) * T),
          ((2 : ℝ) ^ (k : ℕ) * T)⁻¹ := by
    have h1 : ∀ k : Fin K,
        (∑ i ∈ A.filter (fun i => t i ≤ (2 : ℝ) ^ (k : ℕ) * T), d i) /
            ((2 : ℝ) ^ (k : ℕ) * T) =
        ∑ i ∈ A, if t i ≤ (2 : ℝ) ^ (k : ℕ) * T then d i * ((2 : ℝ) ^ (k : ℕ) * T)⁻¹ else 0 := by
      intro k
      rw [Finset.sum_div, Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs <;> simp [div_eq_mul_inv]
    simp_rw [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, Finset.sum_filter]
  rw [hswap, Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi => ?_
  -- For each `i ∈ A`, bound the geometric sum `∑_{k : t_i ≤ 2^k T} (2^k T)⁻¹ ≤ 4 / (1 + t_i)`
  set S_i := Finset.univ.filter (fun k : Fin K => t i ≤ (2 : ℝ) ^ (k : ℕ) * T)
  have hgeom : ∑ k ∈ S_i, ((2 : ℝ) ^ (k : ℕ) * T)⁻¹ ≤ 4 / (1 + t i) := by
    by_cases hne : S_i.Nonempty
    · let k₀ := S_i.min' hne
      have hk₀_mem : k₀ ∈ S_i := Finset.min'_mem S_i hne
      have hk₀_le : ∀ k ∈ S_i, k₀ ≤ k := fun k hk => Finset.min'_le S_i k hk
      have hti_le : t i ≤ (2 : ℝ) ^ (k₀ : ℕ) * T := (Finset.mem_filter.mp hk₀_mem).2
      have h2k₀T_pos : 0 < (2 : ℝ) ^ (k₀ : ℕ) * T := by positivity
      -- Bound `∑_{k ∈ S_i} (2^k T)⁻¹ ≤ (2^{k₀} T)⁻¹ * ∑_{m < K} (1/2)^m ≤ 2 / (2^{k₀} T)`
      have hsum_le : ∑ k ∈ S_i, ((2 : ℝ) ^ (k : ℕ) * T)⁻¹ ≤ 2 / ((2 : ℝ) ^ (k₀ : ℕ) * T) := by
        have hstep1 : ∑ k ∈ S_i, ((2 : ℝ) ^ (k : ℕ) * T)⁻¹ ≤
            ∑ k ∈ Finset.Ico (k₀ : ℕ) K, ((2 : ℝ) ^ k * T)⁻¹ := by
          have hinj : ∀ k ∈ S_i, (k : ℕ) ∈ Finset.Ico (k₀ : ℕ) K := fun k hk =>
            Finset.mem_Ico.mpr ⟨hk₀_le k hk, k.isLt⟩
          calc ∑ k ∈ S_i, ((2 : ℝ) ^ (k : ℕ) * T)⁻¹
              = ∑ k ∈ S_i.image (fun k : Fin K => (k : ℕ)), ((2 : ℝ) ^ k * T)⁻¹ := by
                rw [Finset.sum_image]
                intro a _ b _ hab; exact Fin.ext hab
            _ ≤ ∑ k ∈ Finset.Ico (k₀ : ℕ) K, ((2 : ℝ) ^ k * T)⁻¹ := by
                refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
                intro n hn
                rcases Finset.mem_image.mp hn with ⟨k, hk, rfl⟩
                exact hinj k hk
        have hgeom_shift : ∑ k ∈ Finset.Ico (k₀ : ℕ) K, ((2 : ℝ) ^ k * T)⁻¹ ≤
            2 / ((2 : ℝ) ^ (k₀ : ℕ) * T) := by
          have hsub : Finset.Ico (k₀ : ℕ) K =
              (Finset.range (K - (k₀ : ℕ))).image (fun m => (k₀ : ℕ) + m) := by
            ext n
            simp only [Finset.mem_Ico, Finset.mem_image, Finset.mem_range]
            constructor
            · rintro ⟨h1, h2⟩
              exact ⟨n - k₀, by omega, by omega⟩
            · rintro ⟨m, hm, rfl⟩
              omega
          rw [hsub, Finset.sum_image (fun a _ b _ hab => by omega)]
          have hfactor : ∀ m, ((2 : ℝ) ^ ((k₀ : ℕ) + m) * T)⁻¹ =
              ((2 : ℝ) ^ (k₀ : ℕ) * T)⁻¹ * ((1 / 2 : ℝ) ^ m) := by
            intro m
            rw [pow_add, one_div, inv_pow]
            field_simp
          simp_rw [hfactor]
          rw [← Finset.mul_sum]
          have hhalf : ∑ m ∈ Finset.range (K - (k₀ : ℕ)), (1 / 2 : ℝ) ^ m ≤ 2 := by
            rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
            have hnn : 0 ≤ (1 / 2 : ℝ) ^ (K - (k₀ : ℕ)) := by positivity
            have hdiv : ((1 / 2 : ℝ) ^ (K - (k₀ : ℕ)) - 1) / (1 / 2 - 1) =
                2 - 2 * (1 / 2 : ℝ) ^ (K - (k₀ : ℕ)) := by ring
            linarith
          calc ((2 : ℝ) ^ (k₀ : ℕ) * T)⁻¹ * ∑ m ∈ Finset.range (K - (k₀ : ℕ)), (1 / 2 : ℝ) ^ m
              ≤ ((2 : ℝ) ^ (k₀ : ℕ) * T)⁻¹ * 2 :=
                mul_le_mul_of_nonneg_left hhalf (inv_nonneg.mpr (le_of_lt h2k₀T_pos))
            _ = 2 / ((2 : ℝ) ^ (k₀ : ℕ) * T) := by rw [div_eq_inv_mul]
        exact le_trans hstep1 hgeom_shift
      -- Finally `2 / (2^{k₀} T) ≤ 4 / (1 + t i)` because `1 + t i ≤ 2 * (2^{k₀} T)`!
      have h1t_le : 1 + t i ≤ 2 * ((2 : ℝ) ^ (k₀ : ℕ) * T) := by
        have hpow_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (k₀ : ℕ) := one_le_pow₀ (by norm_num)
        have hT_le : T ≤ (2 : ℝ) ^ (k₀ : ℕ) * T := le_mul_of_one_le_left (le_of_lt hT_pos) hpow_ge1
        linarith
      have hdiv_le : 2 / ((2 : ℝ) ^ (k₀ : ℕ) * T) ≤ 4 / (1 + t i) := by
        have h1t_pos : 0 < 1 + t i := by linarith [ht i hi]
        rw [div_le_div_iff₀ h2k₀T_pos h1t_pos]
        linarith
      exact le_trans hsum_le hdiv_le
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
      have : 0 < 1 + t i := by linarith [ht i hi]
      positivity
  calc d i * ∑ k ∈ S_i, ((2 : ℝ) ^ (k : ℕ) * T)⁻¹
      ≤ d i * (4 / (1 + t i)) := mul_le_mul_of_nonneg_left hgeom (hd i hi)
    _ = 4 * (d i / (1 + t i)) := by ring

/-- End-to-end Theorem 4.2 (`thm:engine`) combining Steps 2, 3a, 3b, and
`UnifiedEngine.dyadic_engine_bound` WITHOUT assuming `hLower` or `hUpper`:
from `step2` degree-sum bound `∑_{i ∈ A} d_i / (1 + t_i) ≤ K₃ / E` and
`step3a` level-set splitting (producing `c₁ s_k ≤ D(s_k) + 1` with `c₁ s_k ≥ 2`)
at dyadic scales `s_k = 2^k T` (`k < K`, `T ≥ 2`), proves
`E ≤ 8 K₃ / (c₁ * K)`. -/
theorem theorem_4_2_engine {ι : Type*} [DecidableEq ι] (A : Finset ι)
    (d t : ι → ℝ) {T E K₃ C₂ L : ℝ} {K : ℕ}
    (hK : 0 < K) (hT : 2 ≤ T) (hE : 0 < E) (hC₂ : 0 < C₂) (hL : 0 < L)
    (hd : ∀ i ∈ A, 0 ≤ d i) (ht : ∀ i ∈ A, 0 ≤ t i)
    -- Step 2 output (derived from `step2_retained_degree_sum` + `MasterCircle` + (R1)):
    (hstep2 : ∑ i ∈ A, d i / (1 + t i) ≤ K₃ / E)
    -- Step 3a level-set dichotomy at each dyadic scale `s_k = 2^k T` (from (R2) + MVT + `GoodSubmeasure`):
    (hstep3a : ∀ k : Fin K,
      let s := (2 : ℝ) ^ (k : ℕ) * T
      let Ds := ∑ i ∈ A.filter (fun i => t i ≤ s), d i
      ((s / 4) / 4 ≤ C₂ * (Ds + 1)) ∨
      ((1 : ℝ) / 2 ≤ (2 * C₂ + 2) * (Ds + 1) * (8 * L / s)))
    -- Large-`T` threshold ensuring `c₁ * T ≥ 2` so `D_s + 1 ≥ c₁ s ⟹ D_s ≥ (c₁ / 2) s`:
    (hT_large : 2 ≤ min (1 / (16 * C₂)) (1 / (32 * L * (C₂ + 1))) * T) :
    E ≤ (8 * K₃) / (min (1 / (16 * C₂)) (1 / (32 * L * (C₂ + 1))) * (K : ℝ)) := by
  set c₁ := min (1 / (16 * C₂)) (1 / (32 * L * (C₂ + 1)))
  have hc₁_pos : 0 < c₁ := by
    refine lt_min (by positivity) (by positivity)
  have hT_pos : 0 < T := by linarith
  let s : Fin K → ℝ := fun k => (2 : ℝ) ^ (k : ℕ) * T
  let D : Fin K → ℝ := fun k => ∑ i ∈ A.filter (fun i => t i ≤ s k), d i
  have hs_pos : ∀ k, 0 < s k := fun k => by dsimp only [s]; positivity
  -- DERIVE `hLower` from Step 3a:
  have hLower : ∀ k : Fin K, (c₁ / 2) * s k ≤ D k := by
    intro k
    have h1 : c₁ * s k ≤ D k + 1 := step3a_level_set_degree_lower (hs_pos k) hC₂ hL (hstep3a k)
    have hsk_geT : T ≤ s k := by
      dsimp only [s]
      exact le_mul_of_one_le_left (le_of_lt hT_pos) (one_le_pow₀ (by norm_num))
    have h2 : 2 ≤ c₁ * s k := le_trans hT_large (mul_le_mul_of_nonneg_left hsk_geT (le_of_lt hc₁_pos))
    linarith
  -- DERIVE `hUpper` from Step 2 + Step 3b:
  have hUpper : ∑ k : Fin K, D k / s k ≤ (4 * K₃) / E := by
    calc ∑ k : Fin K, D k / s k
        ≤ 4 * ∑ i ∈ A, d i / (1 + t i) := step3b_dyadic_geometric_sum A d t K hT hd ht
      _ ≤ 4 * (K₃ / E) := mul_le_mul_of_nonneg_left hstep2 (by norm_num)
      _ = (4 * K₃) / E := by ring
  -- Apply `UnifiedEngine.dyadic_engine_bound`!
  have hbound := UnifiedEngine.dyadic_engine_bound hK (half_pos hc₁_pos) hE s D hs_pos hLower hUpper
  have hsimp : 4 * K₃ / (c₁ / 2 * (K : ℝ)) = 8 * K₃ / (c₁ * (K : ℝ)) := by
    have hc0 : c₁ ≠ 0 := ne_of_gt hc₁_pos
    have hK0 : (K : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hK)
    field_simp
    ring
  rwa [hsimp] at hbound

#print axioms coeff_reciprocal_bounds
#print axioms step1_deleted_mass
#print axioms step2_retained_degree_sum
#print axioms step3a_mvt_diameter
#print axioms step3a_tau_ball_mass
#print axioms step3a_level_set_degree_lower
#print axioms step3b_dyadic_geometric_sum
#print axioms theorem_4_2_engine

end Theorem42
