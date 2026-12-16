import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic
import LocalFiniteness
import MasterCircle

/-!
# Finiteness Away from the Interval (Lemma 5.1)

Formalizes the core quantitative steps of Lemma 5.1 (`lem:away-finite`) of
*Arithmetic measures under logarithmic constraints: rigidity, exposed faces
and the trace problem*, chaining `LocalFiniteness` and `MasterCircle`:
- `dist_log_lower_bound`: if `‖x‖ ≤ R` (`R ≥ 0`) and `η ≤ ‖x - z‖` (`η > 0`),
  then `log⁺ ‖z‖ - C(R, η) ≤ log ‖x - z‖` with explicit constant
  `C(R, η) = max 0 (log (1 / η)) + log (2 * (1 + R))`.
- `away_height_linear_bound`: if `ℓ + ∑_{a : Fin d} log ‖x - z a‖ ≤ 0` for
  some `x` with `‖x‖ ≤ R` and `∀ a, η ≤ ‖x - z a‖`, then
  `ℓ + ∑_{a : Fin d} log⁺ ‖z a‖ ≤ C(R, η) * d`.
- `away_bounded_degree_finite`: combining with
  `LocalFiniteness.finite_bounded_complexity`, any subfamily of a separated
  system whose away-constraints have bounded degree `d_i ≤ D` and linear height
  `h_i ≤ C * d_i` is finite.
- `away_single_circle_energy_decay`: applying
  `MasterCircle.master_single_constraint` with `r = exp(-√d)` gives
  `0 ≤ -I(μ - σ_i) ≤ (√d)⁻¹ - I(μ) ≤ (√d)⁻¹` whenever `I(μ) ≥ 0`.
-/

namespace AwayFiniteness

open Real Finset

/-- Positive part of the logarithm: `log⁺ t = max 0 (log t)`. -/
noncomputable def logPos (t : ℝ) : ℝ := max 0 (Real.log t)

/-- Explicit constant `C(R, η) = max 0 (log (1 / η)) + log (2 * (1 + R))`. -/
noncomputable def awayConst (R η : ℝ) : ℝ :=
  max 0 (Real.log (1 / η)) + Real.log (2 * (1 + R))

theorem awayConst_nonneg {R η : ℝ} (hR : 0 ≤ R) : 0 ≤ awayConst R η := by
  unfold awayConst
  have h1 : 0 ≤ max 0 (Real.log (1 / η)) := le_max_left _ _
  have h2 : 0 ≤ Real.log (2 * (1 + R)) := Real.log_nonneg (by linarith)
  linarith

/-- Uniform lower bound in Lemma 5.1:
for `‖x‖ ≤ R` (`R ≥ 0`) and `η ≤ ‖x - z‖` (`η > 0`),
`log⁺ ‖z‖ - awayConst R η ≤ log ‖x - z‖`. -/
theorem dist_log_lower_bound {R η : ℝ} (hR : 0 ≤ R) (hη : 0 < η)
    {x z : ℂ} (hx : ‖x‖ ≤ R) (hdist : η ≤ ‖x - z‖) :
    logPos ‖z‖ - awayConst R η ≤ Real.log ‖x - z‖ := by
  have hdist_pos : 0 < ‖x - z‖ := lt_of_lt_of_le hη hdist
  have hlog_ge_neg : -max 0 (Real.log (1 / η)) ≤ Real.log ‖x - z‖ := by
    have h1 : -Real.log (1 / η) ≤ Real.log ‖x - z‖ := by
      rw [one_div, Real.log_inv, neg_neg]
      exact Real.log_le_log hη hdist
    have h2 : Real.log (1 / η) ≤ max 0 (Real.log (1 / η)) := le_max_right _ _
    linarith
  have hlog2R_nonneg : 0 ≤ Real.log (2 * (1 + R)) := Real.log_nonneg (by linarith)
  unfold logPos awayConst
  rw [sub_le_iff_le_add, max_le_iff]
  constructor
  · linarith
  · by_cases hz : ‖z‖ ≤ 2 * (1 + R)
    · by_cases hz0 : ‖z‖ = 0
      · rw [hz0, Real.log_zero]; linarith
      · have hz_pos : 0 < ‖z‖ := lt_of_le_of_ne (norm_nonneg z) (Ne.symm hz0)
        have hlogz : Real.log ‖z‖ ≤ Real.log (2 * (1 + R)) := Real.log_le_log hz_pos hz
        linarith
    · push Not at hz
      have hz_pos : 0 < ‖z‖ := by linarith
      have htri : ‖z‖ ≤ ‖x‖ + ‖x - z‖ := by
        have : z = x - (x - z) := by ring
        calc ‖z‖ = ‖x - (x - z)‖ := congrArg norm this
          _ ≤ ‖x‖ + ‖x - z‖ := norm_sub_le _ _
      have hhalf : ‖z‖ ≤ 2 * ‖x - z‖ := by linarith
      have hlogz : Real.log ‖z‖ ≤ Real.log 2 + Real.log ‖x - z‖ := by
        calc Real.log ‖z‖ ≤ Real.log (2 * ‖x - z‖) := Real.log_le_log hz_pos hhalf
          _ = Real.log 2 + Real.log ‖x - z‖ :=
              Real.log_mul (by norm_num) (ne_of_gt hdist_pos)
      have hlog2_le : Real.log 2 ≤ Real.log (2 * (1 + R)) :=
        Real.log_le_log (by norm_num) (by linarith)
      have hmax0 : 0 ≤ max 0 (Real.log (1 / η)) := le_max_left _ _
      linarith

/-- Linear height bound for away-constraints in Lemma 5.1:
if `ℓ + ∑ a, log ‖x - z a‖ ≤ 0` for `‖x‖ ≤ R` and `∀ a, η ≤ ‖x - z a‖`, then
`ℓ + ∑ a, log⁺ ‖z a‖ ≤ awayConst R η * d`. -/
theorem away_height_linear_bound {d : ℕ} {R η ℓ : ℝ} (hR : 0 ≤ R) (hη : 0 < η)
    (x : ℂ) (z : Fin d → ℂ)
    (hx : ‖x‖ ≤ R) (hdist : ∀ a : Fin d, η ≤ ‖x - z a‖)
    (hzero : ℓ + ∑ a : Fin d, Real.log ‖x - z a‖ ≤ 0) :
    ℓ + ∑ a : Fin d, logPos ‖z a‖ ≤ awayConst R η * (d : ℝ) := by
  have hsum : ∑ a : Fin d, (logPos ‖z a‖ - awayConst R η) ≤
      ∑ a : Fin d, Real.log ‖x - z a‖ :=
    Finset.sum_le_sum fun a _ => dist_log_lower_bound hR hη hx (hdist a)
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at hsum
  linarith

/-- Bounded-degree away-constraints form a finite set (chaining `LocalFiniteness`):
if every index in `A` satisfies `S.deg i ≤ D` and `S.ell i + ∑ log⁺ ‖S.pts i a‖ ≤ C * S.deg i`,
then `A` is finite. -/
theorem away_bounded_degree_finite {ι : Type*} (S : LocalFiniteness.SeparatedSystem ι)
    (D : ℕ) {C : ℝ} (hC : 0 ≤ C) :
    Set.Finite {i : ι | S.deg i ≤ D ∧
      S.ell i + ∑ a : Fin (S.deg i), logPos ‖S.pts i a‖ ≤ C * (S.deg i : ℝ)} := by
  have hB : 0 ≤ (D : ℝ) + C * (D : ℝ) := by positivity
  refine (LocalFiniteness.finite_bounded_complexity S ((D : ℝ) + C * (D : ℝ)) hB).subset ?_
  intro i hi
  rcases hi with ⟨hdeg, hht⟩
  have hdegR : (S.deg i : ℝ) ≤ (D : ℝ) := by exact_mod_cast hdeg
  have hht_le : S.ell i + ∑ a : Fin (S.deg i), logPos ‖S.pts i a‖ ≤ C * (D : ℝ) := by
    calc S.ell i + ∑ a : Fin (S.deg i), logPos ‖S.pts i a‖
        ≤ C * (S.deg i : ℝ) := hht
      _ ≤ C * (D : ℝ) := mul_le_mul_of_nonneg_left hdegR hC
  have hCD : 0 ≤ C * (D : ℝ) := by positivity
  refine ⟨by linarith, ?_, ?_⟩
  · have hsum_nonneg : 0 ≤ ∑ a : Fin (S.deg i), logPos ‖S.pts i a‖ :=
      Finset.sum_nonneg fun a _ => le_max_left _ _
    linarith
  · intro a
    have ha_le : logPos ‖S.pts i a‖ ≤ ∑ b : Fin (S.deg i), logPos ‖S.pts i b‖ :=
      Finset.single_le_sum (f := fun b => logPos ‖S.pts i b‖) (fun b _ => le_max_left _ _) (Finset.mem_univ a)
    have hlog_le : Real.log ‖S.pts i a‖ ≤ (D : ℝ) + C * (D : ℝ) := by
      have h1 : Real.log ‖S.pts i a‖ ≤ logPos ‖S.pts i a‖ := le_max_right _ _
      have h2 := S.ell_nonneg i
      linarith
    by_cases hz0 : ‖S.pts i a‖ = 0
    · rw [hz0]; exact le_of_lt (Real.exp_pos _)
    · have hz_pos : 0 < ‖S.pts i a‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz0)
      calc ‖S.pts i a‖ = Real.exp (Real.log ‖S.pts i a‖) := (Real.exp_log hz_pos).symm
        _ ≤ Real.exp ((D : ℝ) + C * (D : ℝ)) := Real.exp_le_exp.mpr hlog_le

/-- Single-constraint energy decay in Lemma 5.1 (chaining `MasterCircle`):
setting `r = exp(-√d)` in `MasterCircle.master_single_constraint` yields
`0 ≤ -I(μ - σ_i) ≤ (√d)⁻¹ - I(μ) ≤ (√d)⁻¹` when `I(μ) ≥ 0`. -/
theorem away_single_circle_energy_decay {d I_μ I_σ I_cross I_diff : ℝ}
    (hd : 0 < d) (hI_μ : 0 ≤ I_μ)
    (hdiff_nonneg : 0 ≤ I_diff)
    (hdiff_expand : I_diff = 2 * I_cross - I_μ - I_σ)
    (hself : -((1 / d) ^ 2 * d * Real.log (1 / Real.exp (-Real.sqrt d))) ≤
      I_σ + 2 * (1 / d * 0))
    (hfubini : I_cross = 0) :
    0 ≤ I_diff ∧ I_diff ≤ (Real.sqrt d)⁻¹ := by
  have hr : 0 < Real.exp (-Real.sqrt d) := Real.exp_pos _
  have hm := MasterCircle.master_single_constraint hd hr hdiff_nonneg hdiff_expand hself hfubini
  refine ⟨hm.1, ?_⟩
  have hlog : Real.log (1 / Real.exp (-Real.sqrt d)) = Real.sqrt d := by
    rw [one_div, Real.log_inv, Real.log_exp, neg_neg]
  have hsimp : d⁻¹ * Real.sqrt d = (Real.sqrt d)⁻¹ := by
    have hsq : Real.sqrt d * Real.sqrt d = d := Real.mul_self_sqrt (le_of_lt hd)
    have hsqrt_ne : Real.sqrt d ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hd)
    have hd_ne : d ≠ 0 := ne_of_gt hd
    field_simp
    linarith
  rw [hlog, hsimp] at hm
  linarith

#print axioms awayConst_nonneg
#print axioms dist_log_lower_bound
#print axioms away_height_linear_bound
#print axioms away_bounded_degree_finite
#print axioms away_single_circle_energy_decay

end AwayFiniteness
