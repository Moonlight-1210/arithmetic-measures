import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.Tactic

/-!
# Extraction of a potential-bounded submeasure (Lemma 4.1)

Formalizes Lemma 4.1 (`lem:good-tau`) of *Arithmetic measures under logarithmic
constraints: rigidity, exposed faces and the trace problem* in Mathlib's
measure theory:
- Nearest-point triangle inequality: if `x ∈ K'` minimizes `‖z - ·‖` over `K'`,
  then `‖x - w‖ ≤ 2 ‖z - w‖` and `log⁻ ‖z - w‖ ≤ log 2 + log⁻ ‖x - w‖` for all `w ∈ K'`.
- Markov extraction on `I₀` with `μ(I₀) ≥ 3/4` and `∫⁻ x in I₀, f x ∂μ ≤ Λ`:
  the good set `K' = {x ∈ I₀ | f x ≤ 4 Λ + 1}` has `μ(K') ≥ 1/2`, and the
  normalized submeasure `τ = (μ K')⁻¹ • μ.restrict K'` is a probability measure
  satisfying `τ ≤ 2 • μ` and `∫⁻ w, log⁻ ‖z - w‖ ∂τ ≤ log 2 + 2 (4 Λ + 1) = 8 Λ + 2 + log 2`.
-/

namespace GoodSubmeasure

open MeasureTheory ENNReal Real
open scoped NNReal

/-- Extended nonnegative negative logarithm `log⁻(r) = max(0, -log r)` for `r > 0`,
and `⊤` at `r = 0`. -/
noncomputable def logNegE (r : ℝ) : ℝ≥0∞ :=
  if r ≤ 0 then ⊤ else ENNReal.ofReal (max 0 (-Real.log r))

/-- Nearest-point distance comparison: if `‖z - x‖ ≤ ‖z - w‖`, then `‖x - w‖ ≤ 2 ‖z - w‖`. -/
theorem nearest_point_dist {z x w : ℂ} (hnear : ‖z - x‖ ≤ ‖z - w‖) :
    ‖x - w‖ ≤ 2 * ‖z - w‖ := by
  have htri : ‖x - w‖ ≤ ‖x - z‖ + ‖z - w‖ := by
    have : x - w = (x - z) + (z - w) := by ring
    rw [this]
    exact norm_add_le _ _
  rw [norm_sub_rev x z] at htri
  linarith

/-- Nearest-point negative-logarithm comparison:
if `‖z - x‖ ≤ ‖z - w‖`, then `logNegE ‖z - w‖ ≤ ENNReal.ofReal (log 2) + logNegE ‖x - w‖`. -/
theorem nearest_point_logNegE {z x w : ℂ} (hnear : ‖z - x‖ ≤ ‖z - w‖) :
    logNegE ‖z - w‖ ≤ ENNReal.ofReal (Real.log 2) + logNegE ‖x - w‖ := by
  have hdist := nearest_point_dist hnear
  unfold logNegE
  by_cases hzw : ‖z - w‖ ≤ 0
  · have hzw0 : ‖z - w‖ = 0 := le_antisymm hzw (norm_nonneg _)
    have hxw0 : ‖x - w‖ ≤ 0 := by linarith
    simp [hzw, hxw0]
  · push Not at hzw
    rw [if_neg (not_le.mpr hzw)]
    by_cases hxw : ‖x - w‖ ≤ 0
    · simp [hxw]
    · push Not at hxw
      rw [if_neg (not_le.mpr hxw)]
      rw [← ENNReal.ofReal_add (Real.log_nonneg (by norm_num)) (le_max_left _ _)]
      apply ENNReal.ofReal_le_ofReal
      have hlog : Real.log ‖x - w‖ ≤ Real.log (2 * ‖z - w‖) :=
        Real.log_le_log hxw hdist
      rw [Real.log_mul (by norm_num) (ne_of_gt hzw)] at hlog
      have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
      have hmax1 : 0 ≤ Real.log 2 + max 0 (-Real.log ‖x - w‖) := by
        linarith [le_max_left (0 : ℝ) (-Real.log ‖x - w‖)]
      have hmax2 : -Real.log ‖z - w‖ ≤ Real.log 2 + max 0 (-Real.log ‖x - w‖) := by
        linarith [le_max_right (0 : ℝ) (-Real.log ‖x - w‖)]
      exact max_le hmax1 hmax2

/-- Markov extraction (Lemma 4.1): given a Borel probability measure `μ`, a measurable
set `I₀` with `μ I₀ ≥ 3/4`, and a measurable function `f : ℝ → ℝ≥0∞` with
`∫⁻ x in I₀, f x ∂μ ≤ Λ` (`Λ : ℝ≥0`), the set `K' = {x ∈ I₀ | f x ≤ 4 Λ + 1}`
satisfies `μ K' ≥ 1/2`, and `τ = (μ K')⁻¹ • μ.restrict K'` is a probability measure
with `τ ≤ 2 • μ`. -/
theorem markov_submeasure_extraction
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (I₀ : Set ℝ) (hI₀_meas : MeasurableSet I₀) (hI₀_mass : (3 / 4 : ℝ≥0∞) ≤ μ I₀)
    (f : ℝ → ℝ≥0∞) (hf_meas : Measurable f) (Λ : ℝ≥0)
    (hInt : ∫⁻ x in I₀, f x ∂μ ≤ (Λ : ℝ≥0∞)) :
    let K' : Set ℝ := {x ∈ I₀ | f x ≤ 4 * (Λ : ℝ≥0∞) + 1}
    let τ : Measure ℝ := (μ K')⁻¹ • μ.restrict K'
    (1 / 2 : ℝ≥0∞) ≤ μ K' ∧
    IsProbabilityMeasure τ ∧
    τ ≤ (2 : ℝ≥0∞) • μ ∧
    (∀ g : ℝ → ℝ≥0∞, ∫⁻ w, g w ∂τ ≤ 2 * ∫⁻ w in K', g w ∂μ) := by
  dsimp only
  set K' : Set ℝ := {x ∈ I₀ | f x ≤ 4 * (Λ : ℝ≥0∞) + 1}
  set τ : Measure ℝ := (μ K')⁻¹ • μ.restrict K'
  have hK'_meas : MeasurableSet K' :=
    hI₀_meas.inter (measurableSet_le hf_meas measurable_const)
  have hK'_sub : K' ⊆ I₀ := fun _ hx => hx.1
  have hbad_sub : I₀ \ K' ⊆ {x ∈ I₀ | 4 * (Λ : ℝ≥0∞) + 1 ≤ f x} := by
    intro x hx
    refine ⟨hx.1, ?_⟩
    have hnot : ¬ f x ≤ 4 * (Λ : ℝ≥0∞) + 1 := fun hle => hx.2 ⟨hx.1, hle⟩
    exact le_of_lt (lt_of_not_ge hnot)
  have hε0 : (4 * (Λ : ℝ≥0∞) + 1) ≠ 0 := by positivity
  have hεtop : (4 * (Λ : ℝ≥0∞) + 1) ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ENNReal.ofNat_ne_top ENNReal.coe_ne_top,
      ENNReal.one_ne_top⟩
  have hmarkov : μ (I₀ \ K') ≤ (Λ : ℝ≥0∞) / (4 * (Λ : ℝ≥0∞) + 1) := by
    calc μ (I₀ \ K')
        ≤ μ {x ∈ I₀ | 4 * (Λ : ℝ≥0∞) + 1 ≤ f x} := measure_mono hbad_sub
      _ = (μ.restrict I₀) {x | 4 * (Λ : ℝ≥0∞) + 1 ≤ f x} := by
            rw [Measure.restrict_apply (measurableSet_le measurable_const hf_meas)]
            congr 1; ext x; exact and_comm
      _ ≤ (∫⁻ x, f x ∂(μ.restrict I₀)) / (4 * (Λ : ℝ≥0∞) + 1) :=
            meas_ge_le_lintegral_div hf_meas.aemeasurable hε0 hεtop
      _ ≤ (Λ : ℝ≥0∞) / (4 * (Λ : ℝ≥0∞) + 1) :=
            ENNReal.div_le_div_right hInt _
  have hquarter : (Λ : ℝ≥0∞) / (4 * (Λ : ℝ≥0∞) + 1) ≤ (1 / 4 : ℝ≥0∞) := by
    rw [ENNReal.div_le_iff_le_mul (Or.inl hε0) (Or.inl hεtop)]
    have h14 : (1 / 4 : ℝ≥0∞) * (4 * (Λ : ℝ≥0∞) + 1) = (Λ : ℝ≥0∞) + 1 / 4 := by
      rw [mul_add, ← mul_assoc, one_div, ENNReal.inv_mul_cancel (by norm_num) (by norm_num),
        one_mul, mul_one]
    rw [h14]
    exact le_self_add
  have hbad_le : μ (I₀ \ K') ≤ (1 / 4 : ℝ≥0∞) := le_trans hmarkov hquarter
  have hsplit : μ I₀ = μ K' + μ (I₀ \ K') := by
    have hunion : K' ∪ (I₀ \ K') = I₀ := by
      ext x
      simp only [Set.mem_union, Set.mem_sdiff]
      constructor
      · rintro (hx | ⟨hx, _⟩)
        · exact hK'_sub hx
        · exact hx
      · intro hx
        by_cases h : x ∈ K'
        · exact Or.inl h
        · exact Or.inr ⟨hx, h⟩
    have hdisj : Disjoint K' (I₀ \ K') := disjoint_sdiff_self_right
    calc μ I₀ = μ (K' ∪ (I₀ \ K')) := by rw [hunion]
      _ = μ K' + μ (I₀ \ K') := measure_union hdisj (hI₀_meas.diff hK'_meas)
  have hhalf : (1 / 2 : ℝ≥0∞) ≤ μ K' := by
    have h34 : (3 / 4 : ℝ≥0∞) ≤ μ K' + (1 / 4 : ℝ≥0∞) := by
      calc (3 / 4 : ℝ≥0∞) ≤ μ I₀ := hI₀_mass
        _ = μ K' + μ (I₀ \ K') := hsplit
        _ ≤ μ K' + (1 / 4 : ℝ≥0∞) := by gcongr
    have hsub : (3 / 4 : ℝ≥0∞) - (1 / 4 : ℝ≥0∞) = (1 / 2 : ℝ≥0∞) := by
      have : (3 / 4 : ℝ≥0∞) = (1 / 2 : ℝ≥0∞) + (1 / 4 : ℝ≥0∞) := by
        have h3 : (3 / 4 : ℝ≥0∞) = ENNReal.ofReal (3 / 4) := by
          rw [ENNReal.ofReal_div_of_pos (by norm_num)]; norm_num
        have h1 : (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2) := by
          rw [ENNReal.ofReal_div_of_pos (by norm_num)]; norm_num
        have h4 : (1 / 4 : ℝ≥0∞) = ENNReal.ofReal (1 / 4) := by
          rw [ENNReal.ofReal_div_of_pos (by norm_num)]; norm_num
        rw [h3, h1, h4, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
        norm_num
      rw [this, ENNReal.add_sub_cancel_right (by norm_num)]
    have := tsub_le_iff_right.mpr h34
    rwa [hsub] at this
  have hK'_ne0 : μ K' ≠ 0 := by
    intro h0
    rw [h0] at hhalf
    have : ¬ (1 / 2 : ℝ≥0∞) ≤ 0 := by norm_num
    exact this hhalf
  have hK'_netop : μ K' ≠ ⊤ := measure_ne_top μ K'
  have hprob : IsProbabilityMeasure τ := by
    refine ⟨?_⟩
    simp only [τ, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ]
    exact ENNReal.inv_mul_cancel hK'_ne0 hK'_netop
  have hinv_le2 : (μ K')⁻¹ ≤ 2 := by
    have h2 : (2 : ℝ≥0∞) = (1 / 2 : ℝ≥0∞)⁻¹ := by
      rw [one_div, inv_inv]
    rw [h2]
    exact ENNReal.inv_le_inv.mpr hhalf
  have hle2μ : τ ≤ (2 : ℝ≥0∞) • μ := by
    intro s
    simp only [τ, Measure.smul_apply, smul_eq_mul]
    calc (μ K')⁻¹ * (μ.restrict K') s
        ≤ 2 * (μ.restrict K') s := by gcongr
      _ ≤ 2 * μ s := by
            have := Measure.restrict_le_self (μ := μ) (s := K') s
            gcongr
  refine ⟨hhalf, hprob, hle2μ, ?_⟩
  intro g
  simp only [τ, lintegral_smul_measure, smul_eq_mul]
  gcongr

/-- Potential bound (4.1) for the extracted probability measure `τ`:
if `∫⁻ w in K', logNegE ‖x - w‖ ∂μ ≤ 4 Λ + 1` at a nearest point `x ∈ K'` to `z`,
then `∫⁻ w, logNegE ‖z - w‖ ∂τ ≤ log 2 + 2 (4 Λ + 1) = 8 Λ + 2 + log 2`. -/
theorem extracted_potential_bound
    (μ : Measure ℝ) (K' : Set ℝ) (τ : Measure ℝ) [IsProbabilityMeasure τ]
    (hτ_supp : ∀ᵐ w ∂τ, w ∈ K')
    (hτ_le : ∀ g : ℝ → ℝ≥0∞, ∫⁻ w, g w ∂τ ≤ 2 * ∫⁻ w in K', g w ∂μ)
    (Λ : ℝ≥0) (z : ℂ) (x : ℝ)
    (hnear : ∀ w ∈ K', ‖z - (x : ℂ)‖ ≤ ‖z - (w : ℂ)‖)
    (hx_bound : ∫⁻ w in K', logNegE ‖(x : ℂ) - (w : ℂ)‖ ∂μ ≤ 4 * (Λ : ℝ≥0∞) + 1) :
    ∫⁻ w, logNegE ‖z - (w : ℂ)‖ ∂τ ≤
      ENNReal.ofReal (Real.log 2) + 2 * (4 * (Λ : ℝ≥0∞) + 1) := by
  have hae : ∀ᵐ (w : ℝ) ∂τ,
      logNegE ‖z - (w : ℂ)‖ ≤
        ENNReal.ofReal (Real.log 2) + logNegE ‖(x : ℂ) - (w : ℂ)‖ :=
    hτ_supp.mono fun w hw => nearest_point_logNegE (hnear w hw)
  calc ∫⁻ w, logNegE ‖z - (w : ℂ)‖ ∂τ
      ≤ ∫⁻ w, (ENNReal.ofReal (Real.log 2) + logNegE ‖(x : ℂ) - (w : ℂ)‖) ∂τ :=
        lintegral_mono_ae hae
    _ = (∫⁻ _w : ℝ, ENNReal.ofReal (Real.log 2) ∂τ) +
          ∫⁻ w, logNegE ‖(x : ℂ) - (w : ℂ)‖ ∂τ :=
        lintegral_add_left measurable_const _
    _ = ENNReal.ofReal (Real.log 2) + ∫⁻ w, logNegE ‖(x : ℂ) - (w : ℂ)‖ ∂τ := by
        rw [lintegral_const, measure_univ, mul_one]
    _ ≤ ENNReal.ofReal (Real.log 2) + 2 * ∫⁻ w in K', logNegE ‖(x : ℂ) - (w : ℂ)‖ ∂μ := by
        gcongr; exact hτ_le _
    _ ≤ ENNReal.ofReal (Real.log 2) + 2 * (4 * (Λ : ℝ≥0∞) + 1) := by
        gcongr

#print axioms nearest_point_dist
#print axioms nearest_point_logNegE
#print axioms markov_submeasure_extraction
#print axioms extracted_potential_bound

end GoodSubmeasure
