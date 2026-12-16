import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-!
# Annulus Residue Bound (Lemma 10.1)

Formalizes the core quantitative inequalities of Lemma 10.1 (`lem:cheb-annulus`)
of *Arithmetic measures under logarithmic constraints: rigidity, exposed faces
and the trace problem*:
- `markov_outer_mass_lt_quarter`: for `R > exp(4 C₀)` (`C₀ > 0`), if
  `∑_{w ∈ W} a w * log⁺ ‖w‖ ≤ C₀`, then the mass on `{w ∈ W | R < ‖w‖}` is
  strictly less than `1 / 4`.
- `inner_mass_ge_quarter`: if the total mass is at least `1 / 2` and the outer
  mass is `< 1 / 4`, then the inner mass on `{w ∈ W | ‖w‖ ≤ R}` is at least `1 / 4`.
- `annulus_good_set_integral_lower`: splitting `∫_{K₀} |g_s| ≥ π R / 2` at
  threshold `c₁ = π R / (4 A)` gives `∫_B |g_s| ≥ π R / 4`.
- `annulus_area_lower_bound`: from `π R / 4 ≤ b M_F + (2 π + 1) √b` (`b ≥ 0`,
  `R > 0`, `M_F ≥ 0`), deduces an explicit positive lower bound `b ≥ η(R, M_F) > 0`.
-/

namespace AnnulusResidue

open Real Finset

/-- Markov inequality for outer mass in Lemma 10.1:
if `a w ≥ 0`, `∑_{w ∈ W} a w * max 0 (log r_w) ≤ C₀`, and `R > exp(4 C₀)` with
`C₀ > 0`, then `∑_{w ∈ W, R < r_w} a w < 1 / 4`. -/
theorem markov_outer_mass_lt_quarter {ι : Type*} [DecidableEq ι] (W : Finset ι)
    (a normW : ι → ℝ) {C₀ R : ℝ}
    (hC₀ : 0 < C₀) (hR : Real.exp (4 * C₀) < R)
    (ha : ∀ w ∈ W, 0 ≤ a w)
    (hlog_sum : ∑ w ∈ W, a w * max 0 (Real.log (normW w)) ≤ C₀) :
    ∑ w ∈ W.filter (fun w => R < normW w), a w < 1 / 4 := by
  have hR_pos : 0 < R := lt_trans (Real.exp_pos _) hR
  have hlogR_gt : 4 * C₀ < Real.log R := by
    have := Real.log_lt_log (Real.exp_pos _) hR
    rwa [Real.log_exp] at this
  have hlogR_pos : 0 < Real.log R := by linarith
  have hmarkov : (∑ w ∈ W.filter (fun w => R < normW w), a w) * Real.log R ≤ C₀ := by
    rw [Finset.sum_mul]
    calc ∑ w ∈ W.filter (fun w => R < normW w), a w * Real.log R
        ≤ ∑ w ∈ W.filter (fun w => R < normW w), a w * max 0 (Real.log (normW w)) := by
          refine Finset.sum_le_sum fun w hw => ?_
          have hwW : w ∈ W := (Finset.mem_filter.mp hw).1
          have hRw : R < normW w := (Finset.mem_filter.mp hw).2
          have hlog_le : Real.log R ≤ max 0 (Real.log (normW w)) :=
            le_trans (Real.log_le_log hR_pos (le_of_lt hRw)) (le_max_right _ _)
          exact mul_le_mul_of_nonneg_left hlog_le (ha w hwW)
      _ ≤ ∑ w ∈ W, a w * max 0 (Real.log (normW w)) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) ?_
          intro w hw _
          exact mul_nonneg (ha w hw) (le_max_left _ _)
      _ ≤ C₀ := hlog_sum
  have hdiv : ∑ w ∈ W.filter (fun w => R < normW w), a w ≤ C₀ / Real.log R :=
    (le_div_iff₀ hlogR_pos).mpr hmarkov
  have hlt : C₀ / Real.log R < 1 / 4 := by
    rw [div_lt_div_iff₀ hlogR_pos (by norm_num : (0 : ℝ) < 4)]
    linarith
  exact lt_of_le_of_lt hdiv hlt

/-- Inner mass lower bound in Lemma 10.1:
if total mass `≥ 1 / 2` and outer mass (`R < normW w`) is `< 1 / 4`, then
the inner mass (`normW w ≤ R`) is `> 1 / 4`. -/
theorem inner_mass_gt_quarter {ι : Type*} [DecidableEq ι] (W : Finset ι)
    (a normW : ι → ℝ) {R : ℝ}
    (htot : 1 / 2 ≤ ∑ w ∈ W, a w)
    (houter : ∑ w ∈ W.filter (fun w => R < normW w), a w < 1 / 4) :
    1 / 4 < ∑ w ∈ W.filter (fun w => ¬ (R < normW w)), a w := by
  have hsplit : ∑ w ∈ W.filter (fun w => R < normW w), a w +
      ∑ w ∈ W.filter (fun w => ¬ (R < normW w)), a w = ∑ w ∈ W, a w :=
    Finset.sum_filter_add_sum_filter_not W (fun w => R < normW w) a
  linarith

/-- Threshold splitting in Lemma 10.1:
if `int_total ≥ π R / 2`, `int_total = int_B + int_Bc`, and
`int_Bc ≤ c₁ * A` where `c₁ = π R / (4 A)` (`A > 0`), then `int_B ≥ π R / 4`. -/
theorem annulus_good_set_integral_lower {R A int_total int_B int_Bc : ℝ}
    (hA : 0 < A)
    (htot : Real.pi * R / 2 ≤ int_total)
    (hsplit : int_total = int_B + int_Bc)
    (hBc : int_Bc ≤ (Real.pi * R / (4 * A)) * A) :
    Real.pi * R / 4 ≤ int_B := by
  have hcancel : (Real.pi * R / (4 * A)) * A = Real.pi * R / 4 := by
    have hA0 : A ≠ 0 := ne_of_gt hA
    field_simp
  linarith

/-- Final area lower bound in Lemma 10.1:
if `b ≥ 0`, `R > 0`, `M_F ≥ 0`, and `π R / 4 ≤ b * M_F + (2 π + 1) * √b`,
then `b ≥ (min 1 (π R / (4 * (M_F + 2 π + 1)))) ^ 2 > 0`. -/
theorem annulus_area_lower_bound {R M_F b : ℝ}
    (hR : 0 < R) (hMF : 0 ≤ M_F) (hb : 0 ≤ b)
    (hineq : Real.pi * R / 4 ≤ b * M_F + (2 * Real.pi + 1) * Real.sqrt b) :
    let δ := min 1 (Real.pi * R / (4 * (M_F + 2 * Real.pi + 1)))
    0 < δ ^ 2 ∧ δ ^ 2 ≤ b := by
  intro δ
  have hpi : 0 < Real.pi := Real.pi_pos
  have hden : 0 < M_F + 2 * Real.pi + 1 := by linarith
  have hδ_pos : 0 < δ := by
    refine lt_min zero_lt_one ?_
    positivity
  refine ⟨sq_pos_of_pos hδ_pos, ?_⟩
  by_contra hlt
  push Not at hlt
  have hsqrt_lt : Real.sqrt b < δ := by
    have h1 : Real.sqrt b < Real.sqrt (δ ^ 2) := Real.sqrt_lt_sqrt hb hlt
    rwa [Real.sqrt_sq (le_of_lt hδ_pos)] at h1
  have hsqrt_le1 : Real.sqrt b ≤ 1 := le_trans (le_of_lt hsqrt_lt) (min_le_left _ _)
  have hb_le_sqrt : b ≤ Real.sqrt b := by
    have hsq : Real.sqrt b * Real.sqrt b = b := Real.mul_self_sqrt hb
    nlinarith [Real.sqrt_nonneg b]
  have hrhs_le : b * M_F + (2 * Real.pi + 1) * Real.sqrt b ≤
      (M_F + 2 * Real.pi + 1) * Real.sqrt b := by
    nlinarith
  have hstrict : (M_F + 2 * Real.pi + 1) * Real.sqrt b <
      (M_F + 2 * Real.pi + 1) * δ :=
    mul_lt_mul_of_pos_left hsqrt_lt hden
  have hδ_le : (M_F + 2 * Real.pi + 1) * δ ≤ Real.pi * R / 4 := by
    have h2 : δ ≤ Real.pi * R / (4 * (M_F + 2 * Real.pi + 1)) := min_le_right _ _
    have h3 : (M_F + 2 * Real.pi + 1) * (Real.pi * R / (4 * (M_F + 2 * Real.pi + 1))) =
        Real.pi * R / 4 := by
      have hden0 : M_F + 2 * Real.pi + 1 ≠ 0 := ne_of_gt hden
      field_simp
    calc (M_F + 2 * Real.pi + 1) * δ
        ≤ (M_F + 2 * Real.pi + 1) * (Real.pi * R / (4 * (M_F + 2 * Real.pi + 1))) :=
          mul_le_mul_of_nonneg_left h2 (le_of_lt hden)
      _ = Real.pi * R / 4 := h3
  linarith

#print axioms markov_outer_mass_lt_quarter
#print axioms inner_mass_gt_quarter
#print axioms annulus_good_set_integral_lower
#print axioms annulus_area_lower_bound

end AnnulusResidue
