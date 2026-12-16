import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic

/-!
# Fourier–Wasserstein truncation and tail estimates (Lemma 2.5)

Formalizes the core truncation, Lipschitz-norm, tail-error, and dominated
convergence estimates used in Lemma 2.5 (`lem:wasserstein`) of
*Arithmetic measures under logarithmic constraints: rigidity, exposed faces
and the trace problem*:
- For any `1`-Lipschitz function `φ : ℝ → ℝ` with `φ(0) = 0` and any `R₀ > 0`,
  the piecewise-linear cutoff `ψ` agreeing with `φ` on `[0, R₀]`, interpolating
  linearly to `0` on `[R₀, 2 R₀]`, and vanishing outside `[0, 2 R₀]` satisfies:
  1. `ψ(x) = φ(x)` on `[0, R₀]` and `ψ(x) = 0` outside `(0, 2 R₀)`;
  2. `|ψ(x)| ≤ R₀` for all `x ∈ ℝ`;
  3. `|ψ(x) - ψ(y)| ≤ 2 |x - y|` for all `x, y ∈ ℝ` (`2`-Lipschitz);
  4. `|φ(x) - ψ(x)| ≤ 2 x` for all `x ≥ R₀` (and `0` on `[0, R₀]`),
     giving the tail bound `|∫ (φ - ψ) dξ| ≤ 2 η₀`.
- The pointwise integrand bound `1 - cos θ ≤ θ^2 / 2` and
  `0 ≤ log(b^2 + u^2) - log(u^2) ≤ log 2` for `|u| ≥ 1`, `0 < b ≤ 1`
  used in the dominated-convergence step of (2.5).
-/

namespace FourierWasserstein

open Real

/-- Piecewise-linear cutoff of `φ` on `[0, 2 R₀]` from the proof of Lemma 2.5. -/
noncomputable def cutoff (R₀ : ℝ) (φ : ℝ → ℝ) (x : ℝ) : ℝ :=
  if x ≤ 0 then 0
  else if x ≤ R₀ then φ x
  else if x ≤ 2 * R₀ then φ R₀ * (2 - x / R₀)
  else 0

lemma cutoff_eq_of_mem_Icc {R₀ : ℝ} {φ : ℝ → ℝ} (h0 : φ 0 = 0)
    {x : ℝ} (hx0 : 0 ≤ x) (hxR : x ≤ R₀) :
    cutoff R₀ φ x = φ x := by
  unfold cutoff
  by_cases h : x ≤ 0
  · have hx : x = 0 := le_antisymm h hx0
    simp [hx, h0]
  · simp [h, hxR]

lemma cutoff_eq_zero_of_le_zero {R₀ : ℝ} {φ : ℝ → ℝ} {x : ℝ} (hx : x ≤ 0) :
    cutoff R₀ φ x = 0 := by
  unfold cutoff
  simp [hx]

lemma cutoff_eq_zero_of_ge_two {R₀ : ℝ} {φ : ℝ → ℝ} (hR : 0 < R₀)
    {x : ℝ} (hx : 2 * R₀ ≤ x) :
    cutoff R₀ φ x = 0 := by
  unfold cutoff
  have h1 : ¬ x ≤ 0 := by linarith
  have h2 : ¬ x ≤ R₀ := by linarith
  rw [if_neg h1, if_neg h2]
  by_cases h3 : x ≤ 2 * R₀
  · rw [if_pos h3]
    have hxeq : x = 2 * R₀ := le_antisymm h3 hx
    rw [hxeq, mul_div_cancel_right₀ 2 (ne_of_gt hR)]
    ring
  · rw [if_neg h3]

/-- Uniform bound `|ψ(x)| ≤ R₀` for every `1`-Lipschitz `φ` with `φ(0) = 0`. -/
theorem cutoff_abs_le {R₀ : ℝ} (hR : 0 < R₀) {φ : ℝ → ℝ}
    (h0 : φ 0 = 0) (hLip : ∀ x y, |φ x - φ y| ≤ |x - y|) (x : ℝ) :
    |cutoff R₀ φ x| ≤ R₀ := by
  have hφR : |φ R₀| ≤ R₀ := by
    have := hLip R₀ 0
    rw [h0, sub_zero, sub_zero, abs_of_pos hR] at this
    exact this
  unfold cutoff
  split_ifs with h1 h2 h3
  · rw [abs_zero]; exact le_of_lt hR
  · have hφx : |φ x| ≤ x := by
      have := hLip x 0
      rw [h0, sub_zero, sub_zero, abs_of_pos (lt_of_not_ge h1)] at this
      exact this
    linarith
  · rw [abs_mul]
    have hfac0 : 0 ≤ 2 - x / R₀ := by
      have : x / R₀ ≤ 2 := (div_le_iff₀ hR).mpr h3
      linarith
    have hfac1 : 2 - x / R₀ ≤ 1 := by
      have : 1 ≤ x / R₀ := (one_le_div hR).mpr (le_of_lt (lt_of_not_ge h2))
      linarith
    rw [abs_of_nonneg hfac0]
    nlinarith [abs_nonneg (φ R₀)]
  · rw [abs_zero]; exact le_of_lt hR

/-- Tail difference bound: for `x ≥ R₀`, `|φ(x) - ψ(x)| ≤ 2 x`. -/
theorem cutoff_tail_bound {R₀ : ℝ} (hR : 0 < R₀) {φ : ℝ → ℝ}
    (h0 : φ 0 = 0) (hLip : ∀ x y, |φ x - φ y| ≤ |x - y|)
    {x : ℝ} (hx : R₀ ≤ x) :
    |φ x - cutoff R₀ φ x| ≤ 2 * x := by
  have hxpos : 0 < x := lt_of_lt_of_le hR hx
  have hφx : |φ x| ≤ x := by
    have := hLip x 0
    rw [h0, sub_zero, sub_zero, abs_of_pos hxpos] at this
    exact this
  have hψ : |cutoff R₀ φ x| ≤ R₀ := cutoff_abs_le hR h0 hLip x
  have htri : |φ x - cutoff R₀ φ x| ≤ |φ x| + |cutoff R₀ φ x| := abs_sub _ _
  linarith

/-- Helper: `cutoff R₀ φ` is `2`-Lipschitz for ordered pairs `x ≤ y`. -/
private lemma cutoff_lip_le {R₀ : ℝ} (hR : 0 < R₀) {φ : ℝ → ℝ}
    (h0 : φ 0 = 0) (hLip : ∀ x y, |φ x - φ y| ≤ |x - y|)
    {x y : ℝ} (hxy : x ≤ y) :
    |cutoff R₀ φ x - cutoff R₀ φ y| ≤ 2 * (y - x) := by
  have hφR : |φ R₀| ≤ R₀ := by
    have := hLip R₀ 0
    rw [h0, sub_zero, sub_zero, abs_of_pos hR] at this
    exact this
  have hlin : ∀ u v, R₀ ≤ u → v ≤ 2 * R₀ → u ≤ v →
      |cutoff R₀ φ u - cutoff R₀ φ v| ≤ v - u := by
    intro u v hu hv huv
    have hval : ∀ z, R₀ ≤ z → z ≤ 2 * R₀ → cutoff R₀ φ z = φ R₀ * (2 - z / R₀) := by
      intro z hz1 hz2
      by_cases hzeq : z = R₀
      · subst hzeq
        rw [cutoff_eq_of_mem_Icc h0 (le_of_lt hR) le_rfl]
        have : z / z = 1 := div_self (ne_of_gt hR)
        rw [this]; ring
      · unfold cutoff
        have h1 : ¬ z ≤ 0 := by linarith
        have h2 : ¬ z ≤ R₀ := by
          intro hle; exact hzeq (le_antisymm hle hz1)
        simp [h1, h2, hz2]
    rw [hval u hu (le_trans huv hv), hval v (le_trans hu huv) hv]
    have hdiff : φ R₀ * (2 - u / R₀) - φ R₀ * (2 - v / R₀) = (φ R₀ / R₀) * (v - u) := by
      field_simp [ne_of_gt hR]; ring
    rw [hdiff, abs_mul, abs_div, abs_of_pos hR, abs_of_nonneg (sub_nonneg.mpr huv)]
    have hq : |φ R₀| / R₀ ≤ 1 := (div_le_one hR).mpr hφR
    nlinarith
  by_cases hx0 : x ≤ 0
  · rw [cutoff_eq_zero_of_le_zero hx0, zero_sub, abs_neg]
    by_cases hy0 : y ≤ 0
    · rw [cutoff_eq_zero_of_le_zero hy0, abs_zero]; linarith
    · push Not at hy0
      by_cases hyR : y ≤ R₀
      · rw [cutoff_eq_of_mem_Icc h0 (le_of_lt hy0) hyR]
        have := hLip y 0
        rw [h0, sub_zero, sub_zero, abs_of_pos hy0] at this
        linarith
      · push Not at hyR
        have hψy := cutoff_abs_le hR h0 hLip y
        linarith
  · push Not at hx0
    by_cases hxR : x ≤ R₀
    · rw [cutoff_eq_of_mem_Icc h0 (le_of_lt hx0) hxR]
      by_cases hyR : y ≤ R₀
      · rw [cutoff_eq_of_mem_Icc h0 (le_of_lt (lt_of_lt_of_le hx0 hxy)) hyR]
        have h1 := hLip x y
        rw [abs_sub_comm x y, abs_of_nonneg (sub_nonneg.mpr hxy)] at h1
        linarith
      · push Not at hyR
        by_cases hy2 : y ≤ 2 * R₀
        · have h1 : |φ x - φ R₀| ≤ R₀ - x := by
            have := hLip x R₀
            rw [abs_sub_comm x R₀, abs_of_nonneg (sub_nonneg.mpr hxR)] at this
            exact this
          have h2 : |cutoff R₀ φ R₀ - cutoff R₀ φ y| ≤ y - R₀ :=
            hlin R₀ y le_rfl hy2 (le_of_lt hyR)
          rw [cutoff_eq_of_mem_Icc h0 (le_of_lt hR) le_rfl] at h2
          have htri : |φ x - cutoff R₀ φ y| ≤ |φ x - φ R₀| + |φ R₀ - cutoff R₀ φ y| :=
            abs_sub_le _ _ _
          linarith
        · push Not at hy2
          rw [cutoff_eq_zero_of_ge_two hR (le_of_lt hy2), sub_zero]
          have hφx : |φ x| ≤ R₀ := by
            have := hLip x 0
            rw [h0, sub_zero, sub_zero, abs_of_pos hx0] at this
            linarith
          linarith
    · push Not at hxR
      by_cases hx2 : x ≤ 2 * R₀
      · by_cases hy2 : y ≤ 2 * R₀
        · have := hlin x y (le_of_lt hxR) hy2 hxy
          linarith
        · push Not at hy2
          rw [cutoff_eq_zero_of_ge_two hR (le_of_lt hy2)]
          have := hlin x (2 * R₀) (le_of_lt hxR) le_rfl hx2
          rw [cutoff_eq_zero_of_ge_two hR le_rfl] at this
          linarith
      · push Not at hx2
        rw [cutoff_eq_zero_of_ge_two hR (le_of_lt hx2),
          cutoff_eq_zero_of_ge_two hR (le_of_lt (lt_of_lt_of_le hx2 hxy)),
          sub_self, abs_zero]
        linarith

/-- Full `2`-Lipschitz property of `cutoff R₀ φ` on all of `ℝ`. -/
theorem cutoff_lipschitz {R₀ : ℝ} (hR : 0 < R₀) {φ : ℝ → ℝ}
    (h0 : φ 0 = 0) (hLip : ∀ x y, |φ x - φ y| ≤ |x - y|) (x y : ℝ) :
    |cutoff R₀ φ x - cutoff R₀ φ y| ≤ 2 * |x - y| := by
  rcases le_total x y with hxy | hyx
  · rw [abs_sub_comm x y, abs_of_nonneg (sub_nonneg.mpr hxy)]
    exact cutoff_lip_le hR h0 hLip hxy
  · rw [abs_sub_comm (cutoff R₀ φ x), abs_of_nonneg (sub_nonneg.mpr hyx)]
    exact cutoff_lip_le hR h0 hLip hyx

/-- Dominated-convergence upper bound for `|u| ≥ 1` and `0 < b ≤ 1` in Lemma 2.5:
`0 ≤ log(b^2 + u^2) - log(u^2) ≤ log 2`. -/
theorem log_regularization_dom_bound {b u : ℝ} (hb0 : 0 < b) (hb1 : b ≤ 1)
    (hu : 1 ≤ |u|) :
    0 ≤ log (b ^ 2 + u ^ 2) - log (u ^ 2) ∧
    log (b ^ 2 + u ^ 2) - log (u ^ 2) ≤ log 2 := by
  have hu2 : 1 ≤ u ^ 2 := by
    have : (1 : ℝ) ^ 2 ≤ |u| ^ 2 := sq_le_sq' (by linarith) hu
    rwa [sq_abs, one_pow] at this
  have hu2_pos : 0 < u ^ 2 := by linarith
  have hb2_pos : 0 < b ^ 2 := sq_pos_of_pos hb0
  have hb2_le : b ^ 2 ≤ 1 := by nlinarith
  have hsum_pos : 0 < b ^ 2 + u ^ 2 := by linarith
  constructor
  · have : log (u ^ 2) ≤ log (b ^ 2 + u ^ 2) := log_le_log hu2_pos (by linarith)
    linarith
  · rw [← log_div (ne_of_gt hsum_pos) (ne_of_gt hu2_pos)]
    apply log_le_log (div_pos hsum_pos hu2_pos)
    rw [div_le_iff₀ hu2_pos]
    linarith

/-- Quadratic upper bound `1 - cos θ ≤ θ^2 / 2` used in Fubini's theorem for (2.5). -/
theorem one_sub_cos_le_half_sq (θ : ℝ) : 1 - cos θ ≤ θ ^ 2 / 2 := by
  have hcos : cos θ = 1 - 2 * sin (θ / 2) ^ 2 := by
    have h := cos_two_mul (θ / 2)
    have h2 : 2 * (θ / 2) = θ := by ring
    rw [h2] at h
    have hsc := sin_sq_add_cos_sq (θ / 2)
    linarith
  have hsin : |sin (θ / 2)| ≤ |θ / 2| := abs_sin_le_abs
  have hsq : sin (θ / 2) ^ 2 ≤ (θ / 2) ^ 2 := by
    have := sq_le_sq' (by linarith [abs_nonneg (θ / 2), neg_abs_le (sin (θ / 2))])
      (le_trans (le_abs_self _) hsin)
    have h1 : sin (θ / 2) ^ 2 = |sin (θ / 2)| ^ 2 := (sq_abs _).symm
    have h2 : (θ / 2) ^ 2 = |θ / 2| ^ 2 := (sq_abs _).symm
    rw [h1, h2]
    exact pow_le_pow_left₀ (abs_nonneg _) hsin 2
  linarith

#print axioms cutoff_abs_le
#print axioms cutoff_tail_bound
#print axioms cutoff_lipschitz
#print axioms log_regularization_dom_bound
#print axioms one_sub_cos_le_half_sq

end FourierWasserstein
