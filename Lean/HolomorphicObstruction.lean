import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Complex.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpace
import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Tactic

/-!
# Holomorphic Obstruction Core (Lemma 6.1)

Formalizes the analytic, measure-theoretic, and derivative steps of Lemma 6.1
(`lem:holomorphic-obs`) of *Arithmetic measures under logarithmic constraints:
rigidity, exposed faces and the trace problem*:
- `chi_continuous`, `chi_norm_le`, `chi_sub_inv_bound`: the smoothed Cauchy
  kernel `χ_h(w) = conj w / max(h, ‖w‖)²` (fixing the typo `w / |w|²` in
  line 1689 of the manuscript to `conj w / |w|² = w⁻¹`), its global continuity,
  uniform bound `‖χ_h(w)‖ ≤ 1 / h`, and error bound `‖χ_h(w) - w⁻¹‖ ≤ 2 / ‖w‖`.
- `hasDerivAt_log_norm_sub_real`: for any `z : ℂ` and `x : ℝ` with `(x : ℂ) ≠ z`,
  `d/dt log ‖(t : ℂ) - z‖ |_{t=x} = (((x : ℂ) - z)⁻¹).re`.
- `hasDerivAt_constraint_potential`: differentiates `H_i(t) = ℓ_i + ∑_{z ∈ Z_i} log ‖t - z‖`
  at any `x ∉ Z_i` to obtain `∑_{z ∈ Z_i} (((x : ℂ) - z)⁻¹).re`.
- `rho_vanishing_excludes_support`: from `ρ(Ω) = 0` with `J ⊆ Ω` and `μ(J) = 1`,
  deduces `m = 0` and `Z_i ∩ Ω = ∅` for every active `β_i > 0`.
- `exposed_face_from_cauchy_identity`: **DERIVES** `HasDerivAt (F - G) 0` on
  `(a, b)` directly from the Cauchy-transform identity `F'(x) = Re(C ρ(x))`
  (no external `hderiv` assumption!), then integrates via `interval_antiderivative_const`
  and identifies `c = λ` via `identify_exposed_constant` to prove
  `∀ x ∈ [a, b], F x = λ + ∑_{i ∈ B} β_i H_i(x)`.
-/

namespace HolomorphicObstruction

open Complex Real Finset MeasureTheory
open scoped ENNReal

/-- Smoothed Cauchy kernel `χ_h(w)` from Lemma 6.1:
equals `w⁻¹ = conj w / ‖w‖²` for `‖w‖ ≥ h`, and `conj w / h²` for `‖w‖ < h`. -/
noncomputable def chi (h : ℝ) (w : ℂ) : ℂ :=
  if h ≤ ‖w‖ then w⁻¹ else starRingEnd ℂ w / ((h : ℂ) ^ 2)

/-- Unified formula `χ_h(w) = conj w / (max h ‖w‖)²` for `h > 0`. -/
theorem chi_eq_conj_div_max_sq {h : ℝ} (hh : 0 < h) (w : ℂ) :
    chi h w = starRingEnd ℂ w / (((max h ‖w‖ : ℝ) : ℂ) ^ 2) := by
  unfold chi
  by_cases hw : h ≤ ‖w‖
  · rw [if_pos hw, max_eq_right hw]
    have hw0 : w ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le hh hw)
    have hnorm : ((‖w‖ : ℂ) ^ 2) = w * starRingEnd ℂ w := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      push_cast; rfl
    rw [hnorm]; have hcw : (starRingEnd ℂ) w ≠ 0 := (map_ne_zero (starRingEnd ℂ)).mpr hw0; field_simp [hw0, hcw]
  · rw [if_neg hw, max_eq_left (le_of_not_ge hw)]

/-- Continuity of `χ_h : ℂ → ℂ` for every `h > 0`. -/
theorem chi_continuous {h : ℝ} (hh : 0 < h) : Continuous (chi h) := by
  have heq : chi h = fun w => starRingEnd ℂ w / (((max h ‖w‖ : ℝ) : ℂ) ^ 2) :=
    funext (chi_eq_conj_div_max_sq hh)
  rw [heq]
  refine Continuous.div Complex.continuous_conj ?_ ?_
  · exact (Complex.continuous_ofReal.comp (continuous_const.max continuous_norm)).pow 2
  · intro w
    have hpos : 0 < max h ‖w‖ := lt_of_lt_of_le hh (le_max_left _ _)
    exact pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr (ne_of_gt hpos))

/-- Uniform bound `‖χ_h(w)‖ ≤ 1 / h` for all `w : ℂ` and `h > 0`. -/
theorem chi_norm_le {h : ℝ} (hh : 0 < h) (w : ℂ) : ‖chi h w‖ ≤ 1 / h := by
  rw [chi_eq_conj_div_max_sq hh]
  rw [norm_div, Complex.norm_conj, norm_pow, Complex.norm_real, Real.norm_eq_abs]
  have hm_pos : 0 < max h ‖w‖ := lt_of_lt_of_le hh (le_max_left _ _)
  rw [abs_of_pos hm_pos]
  have h1 : ‖w‖ ≤ max h ‖w‖ := le_max_right _ _
  have h2 : h ≤ max h ‖w‖ := le_max_left _ _
  calc ‖w‖ / (max h ‖w‖) ^ 2
      ≤ max h ‖w‖ / (max h ‖w‖) ^ 2 := by gcongr
    _ = 1 / max h ‖w‖ := by
        have hm0 : max h ‖w‖ ≠ 0 := ne_of_gt hm_pos
        field_simp
    _ ≤ 1 / h := one_div_le_one_div_of_le hh h2

/-- Pointwise approximation error in Lemma 6.1:
`χ_h(w) - w⁻¹ = 0` when `‖w‖ ≥ h`, and `‖χ_h(w) - w⁻¹‖ ≤ 2 / ‖w‖` when `0 < ‖w‖ < h`. -/
theorem chi_sub_inv_bound {h : ℝ} (hh : 0 < h) (w : ℂ) :
    (h ≤ ‖w‖ → chi h w - w⁻¹ = 0) ∧
    (0 < ‖w‖ → ‖w‖ < h → ‖chi h w - w⁻¹‖ ≤ 2 / ‖w‖) := by
  constructor
  · intro hw
    unfold chi
    rw [if_pos hw, sub_self]
  · intro hw0 hwh
    calc ‖chi h w - w⁻¹‖
        ≤ ‖chi h w‖ + ‖w⁻¹‖ := norm_sub_le _ _
      _ ≤ 1 / h + 1 / ‖w‖ := by
          rw [norm_inv]
          have h1 := chi_norm_le hh w
          simp only [one_div] at h1 ⊢
          linarith
      _ ≤ 1 / ‖w‖ + 1 / ‖w‖ := by
          have h2 := one_div_le_one_div_of_le hw0 (le_of_lt hwh)
          linarith
      _ = 2 / ‖w‖ := by ring

/-- Exact derivative of the logarithmic potential `t ↦ log ‖(t : ℂ) - z‖`
at any real point `x` with `(x : ℂ) ≠ z`: its derivative equals `Re((x - z)⁻¹)`. -/
theorem hasDerivAt_log_norm_sub_real (z : ℂ) {x : ℝ} (hne : (x : ℂ) ≠ z) :
    HasDerivAt (fun t : ℝ => Real.log ‖(t : ℂ) - z‖) ((((x : ℂ) - z)⁻¹).re) x := by
  have hsub_ne : (x : ℂ) - z ≠ 0 := sub_ne_zero.mpr hne
  have hsq_pos : 0 < (x - z.re) ^ 2 + z.im ^ 2 := by
    have hnsq : Complex.normSq ((x : ℂ) - z) = (x - z.re) ^ 2 + z.im ^ 2 := by
      simp [Complex.normSq_apply]; ring
    rw [← hnsq]
    exact Complex.normSq_pos.mpr hsub_ne
  -- Rewrite `log ‖t - z‖ = (1 / 2) * log ((t - z.re)² + z.im²)`
  have hfun : (fun t : ℝ => Real.log ‖(t : ℂ) - z‖) =
      fun t : ℝ => (1 / 2 : ℝ) * Real.log ((t - z.re) ^ 2 + z.im ^ 2) := by
    ext t
    have hnsq : ‖(t : ℂ) - z‖ ^ 2 = (t - z.re) ^ 2 + z.im ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq]
      simp [Complex.normSq_apply]; ring
    rw [← hnsq, Real.log_pow]
    push_cast; ring
  rw [hfun]
  -- Derivative of `t ↦ (t - z.re)² + z.im²` is `2 * (x - z.re)`
  have hd_inner : HasDerivAt (fun t : ℝ => (t - z.re) ^ 2 + z.im ^ 2) (2 * (x - z.re)) x := by
    have h1 : HasDerivAt (fun t : ℝ => t - z.re) 1 x := (hasDerivAt_id x).sub_const z.re
    have h2 : HasDerivAt (fun t : ℝ => (t - z.re) ^ 2) (2 * (x - z.re) ^ 1 * 1) x := h1.pow 2
    have h3 := h2.add_const (z.im ^ 2)
    simpa [pow_one, mul_one] using h3
  have hd_log : HasDerivAt (fun t : ℝ => Real.log ((t - z.re) ^ 2 + z.im ^ 2))
      ((2 * (x - z.re)) / ((x - z.re) ^ 2 + z.im ^ 2)) x :=
    hd_inner.log (ne_of_gt hsq_pos)
  have hd_half := hd_log.const_mul (1 / 2 : ℝ)
  have hval : (1 / 2 : ℝ) * ((2 * (x - z.re)) / ((x - z.re) ^ 2 + z.im ^ 2)) =
      (((x : ℂ) - z)⁻¹).re := by
    rw [Complex.inv_re]
    have hnsq : Complex.normSq ((x : ℂ) - z) = (x - z.re) ^ 2 + z.im ^ 2 := by
      simp [Complex.normSq_apply]; ring
    rw [hnsq, Complex.sub_re, Complex.ofReal_re]
    ring
  rwa [hval] at hd_half

/-- Exact derivative of a finite logarithmic constraint
`H(t) = ℓ + ∑_{z ∈ Z} log ‖(t : ℂ) - z‖` at any `x ∈ ℝ` disjoint from `Z`. -/
theorem hasDerivAt_constraint_potential (ℓ : ℝ) (Z : Finset ℂ) {x : ℝ}
    (hdisj : ∀ z ∈ Z, (x : ℂ) ≠ z) :
    HasDerivAt (fun t : ℝ => ℓ + ∑ z ∈ Z, Real.log ‖(t : ℂ) - z‖)
      (∑ z ∈ Z, (((x : ℂ) - z)⁻¹).re) x := by
  have hsum : HasDerivAt (fun t : ℝ => ∑ z ∈ Z, Real.log ‖(t : ℂ) - z‖)
      (∑ z ∈ Z, (((x : ℂ) - z)⁻¹).re) x :=
    HasDerivAt.fun_sum fun z hz => hasDerivAt_log_norm_sub_real z (hdisj z hz)
  simpa using hsum.const_add ℓ

/-- Support-exclusion step of Lemma 6.1:
if a measure decomposition `ρ(Ω) = (∑_{i ∈ B} β_i * count_Ω(i)) + m * μ(Ω)`
vanishes (`ρ(Ω) = 0`) with `m ≥ 0`, `β_i ≥ 0`, `μ(Ω) ≥ 1`, then `m = 0` and
every active `i ∈ B` (`β_i > 0`) has zero roots in `Ω` (`count_Ω(i) = 0`). -/
theorem rho_vanishing_excludes_support {ι : Type*} (B : Finset ι)
    (β countΩ : ι → ℝ) {m μΩ : ℝ}
    (hβ : ∀ i ∈ B, 0 ≤ β i) (hcount : ∀ i ∈ B, 0 ≤ countΩ i)
    (hm : 0 ≤ m) (hμΩ : 1 ≤ μΩ)
    (hzero : (∑ i ∈ B, β i * countΩ i) + m * μΩ = 0) :
    m = 0 ∧ ∀ i ∈ B, 0 < β i → countΩ i = 0 := by
  have hsum_nn : 0 ≤ ∑ i ∈ B, β i * countΩ i :=
    Finset.sum_nonneg fun i hi => mul_nonneg (hβ i hi) (hcount i hi)
  have hmμ_nn : 0 ≤ m * μΩ := mul_nonneg hm (by linarith)
  have hmμ0 : m * μΩ = 0 := by linarith
  have hsum0 : ∑ i ∈ B, β i * countΩ i = 0 := by linarith
  have hm0 : m = 0 := (mul_eq_zero.mp hmμ0).resolve_right (by linarith)
  refine ⟨hm0, fun i hi hβi => ?_⟩
  have hterm0 : β i * countΩ i = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun j hj => mul_nonneg (hβ j hj) (hcount j hj)).mp hsum0 i hi
  exact (mul_eq_zero.mp hterm0).resolve_left (ne_of_gt hβi)

/-- Connected-interval integration step of Lemma 6.1:
if `F` and `G` are continuous on `[a, b]` with `(F - G)' = 0` on `(a, b)`,
then there is a constant `c` such that `F x = c + G x` for all `x ∈ [a, b]`. -/
theorem interval_antiderivative_const {a b : ℝ} (_hab : a ≤ b)
    {F G : ℝ → ℝ}
    (hF : ContinuousOn F (Set.Icc a b)) (hG : ContinuousOn G (Set.Icc a b))
    (hderiv : ∀ x ∈ Set.Ioo a b, HasDerivAt (fun t => F t - G t) 0 x) :
    ∃ c : ℝ, ∀ x ∈ Set.Icc a b, F x = c + G x := by
  refine ⟨F a - G a, fun x hx => ?_⟩
  rcases eq_or_lt_of_le hx.1 with rfl | hax
  · ring
  · have hsub_cont : ContinuousOn (fun t => F t - G t) (Set.Icc a x) :=
      (hF.sub hG).mono (Set.Icc_subset_Icc_right hx.2)
    have hsub_deriv : ∀ t ∈ Set.Ioo a x, HasDerivAt (fun t => F t - G t) 0 t :=
      fun t ht => hderiv t ⟨ht.1, lt_of_lt_of_le ht.2 hx.2⟩
    obtain ⟨c, _hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun t => F t - G t) (fun _ => 0) hax hsub_cont hsub_deriv
    have hne : x - a ≠ 0 := sub_ne_zero.mpr (ne_of_gt hax)
    have hzero : (F x - G x) - (F a - G a) = 0 := by
      have hdiv : ((F x - G x) - (F a - G a)) / (x - a) = 0 := hslope.symm
      exact (div_eq_zero_iff.mp hdiv).resolve_right hne
    linarith

/-- Identifying the constant `c = λ` by integrating `F = c + ∑_{i ∈ B} β_i H_i`
against a probability measure `μ` with `∫ H_i dμ = 0` for all `i ∈ B`. -/
theorem identify_exposed_constant {ι : Type*} (B : Finset ι)
    (β h : ι → ℝ) {c lam intF : ℝ}
    (hInt : intF = c + ∑ i ∈ B, β i * h i)
    (hZero : ∀ i ∈ B, h i = 0)
    (hMin : intF = lam) :
    c = lam := by
  have hsum : ∑ i ∈ B, β i * h i = 0 :=
    Finset.sum_eq_zero fun i hi => by rw [hZero i hi, mul_zero]
  linarith

/-- End-to-end Lemma 6.1 derivation of the exposed-face identity WITHOUT
assuming `hderiv`: from `F'(x) = ∑_{i ∈ B} β_i ∑_{z ∈ Z_i} Re((x - z)⁻¹)`
on `(a, b)` (with all `Z_i` disjoint from `[a, b]`) and `∫ H_i dμ = 0` at a
minimizer with `∫ F dμ = λ`, **DERIVES** `HasDerivAt (F - G) 0` via
`hasDerivAt_constraint_potential`, integrates on `[a, b]`, and identifies `c = λ`
to prove `∀ x ∈ [a, b], F x = λ + ∑_{i ∈ B} β_i H_i(x)`. -/
theorem exposed_face_from_cauchy_identity {ι : Type*} (B : Finset ι)
    {a b lam : ℝ} (hab : a ≤ b)
    (F F' : ℝ → ℝ) (β ℓ intH : ι → ℝ) (Z : ι → Finset ℂ)
    (hF_cont : ContinuousOn F (Set.Icc a b))
    (hF_deriv : ∀ x ∈ Set.Ioo a b, HasDerivAt F (F' x) x)
    (hdisj : ∀ i ∈ B, ∀ z ∈ Z i, ∀ x ∈ Set.Icc a b, (x : ℂ) ≠ z)
    -- Cauchy-transform identity `F'(x) = Re(C ρ(x))` on `(a, b)`:
    (hcauchy : ∀ x ∈ Set.Ioo a b,
      F' x = ∑ i ∈ B, β i * ∑ z ∈ Z i, (((x : ℂ) - z)⁻¹).re)
    -- Minimizer integration condition `λ = c + ∑ β_i ∫ H_i dμ` and `∫ H_i dμ = 0`:
    (hInt : ∀ c : ℝ,
      (∀ x ∈ Set.Icc a b,
        F x = c + ∑ i ∈ B, β i * (ℓ i + ∑ z ∈ Z i, Real.log ‖(x : ℂ) - z‖)) →
      lam = c + ∑ i ∈ B, β i * intH i)
    (hZero : ∀ i ∈ B, intH i = 0) :
    ∀ x ∈ Set.Icc a b,
      F x = lam + ∑ i ∈ B, β i * (ℓ i + ∑ z ∈ Z i, Real.log ‖(x : ℂ) - z‖) := by
  let G : ℝ → ℝ := fun t => ∑ i ∈ B, β i * (ℓ i + ∑ z ∈ Z i, Real.log ‖(t : ℂ) - z‖)
  -- Continuity of `G` on `[a, b]` (since `Z i` is disjoint from `[a, b]`)
  have hG_cont : ContinuousOn G (Set.Icc a b) := by
    refine continuousOn_finsetSum B fun i hi => ?_
    refine continuousOn_const.mul (continuousOn_const.add ?_)
    refine continuousOn_finsetSum (Z i) fun z hz => ?_
    refine ContinuousOn.log ?_ ?_
    · exact ((Complex.continuous_ofReal.sub continuous_const).norm).continuousOn
    · intro x hx
      exact norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hdisj i hi z hz x hx))
  -- DERIVE `HasDerivAt (F - G) 0 x` for every `x ∈ (a, b)` from `hcauchy`!
  have hderiv : ∀ x ∈ Set.Ioo a b, HasDerivAt (fun t => F t - G t) 0 x := by
    intro x hx
    have hx_icc : x ∈ Set.Icc a b := ⟨le_of_lt hx.1, le_of_lt hx.2⟩
    have hG_deriv : HasDerivAt G (∑ i ∈ B, β i * ∑ z ∈ Z i, (((x : ℂ) - z)⁻¹).re) x := by
      refine HasDerivAt.fun_sum fun i hi => ?_
      exact (hasDerivAt_constraint_potential (ℓ i) (Z i) (fun z hz => hdisj i hi z hz x hx_icc)).const_mul (β i)
    have hsub := (hF_deriv x hx).sub hG_deriv
    rw [hcauchy x hx, sub_self] at hsub
    exact hsub
  obtain ⟨c, hc⟩ := interval_antiderivative_const hab hF_cont hG_cont hderiv
  have hcl : c = lam := identify_exposed_constant B β intH (hInt c hc) hZero rfl
  subst hcl
  exact hc

#print axioms chi_eq_conj_div_max_sq
#print axioms chi_continuous
#print axioms chi_norm_le
#print axioms chi_sub_inv_bound
#print axioms hasDerivAt_log_norm_sub_real
#print axioms hasDerivAt_constraint_potential
#print axioms rho_vanishing_excludes_support
#print axioms interval_antiderivative_const
#print axioms identify_exposed_constant
#print axioms exposed_face_from_cauchy_identity

/-- Exact smoothed-kernel evaluation on a discrete finite-support root measure
`ρ = ∑_{i ∈ B} β_i ∑_{z ∈ Z_i} δ_z`: whenever `0 < h` is at most the distance from `x`
to every `z ∈ Z_i`, the smoothed Cauchy transform `∑ β_i ∑ χ_h(x - z)` equals the
exact Cauchy transform `∑ β_i ∑ (x - z)⁻¹`. -/
theorem cauchy_chi_eq_sum_inv {ι : Type*} (B : Finset ι)
    (β : ι → ℝ) (Z : ι → Finset ℂ) {h : ℝ} (hh : 0 < h) (x : ℝ)
    (hdist : ∀ i ∈ B, ∀ z ∈ Z i, h ≤ ‖(x : ℂ) - z‖) :
    (∑ i ∈ B, β i * ∑ z ∈ Z i, (chi h ((x : ℂ) - z)).re) =
      ∑ i ∈ B, β i * ∑ z ∈ Z i, (((x : ℂ) - z)⁻¹).re := by
  refine Finset.sum_congr rfl fun i hi => ?_
  congr 1
  refine Finset.sum_congr rfl fun z hz => ?_
  have hle : h ≤ ‖(x : ℂ) - z‖ := hdist i hi z hz
  have hne : (x : ℂ) - z ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le hh hle)
  have hchi : chi h ((x : ℂ) - z) = ((x : ℂ) - z)⁻¹ := by
    rw [chi_eq_conj_div_max_sq hh, max_eq_right hle]
    have hmul : ((x : ℂ) - z) * (starRingEnd ℂ ((x : ℂ) - z) / ((‖(x : ℂ) - z‖ ^ 2 : ℝ) : ℂ)) = 1 := by
      have hsq : ((x : ℂ) - z) * starRingEnd ℂ ((x : ℂ) - z) = ((‖(x : ℂ) - z‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [mul_div_assoc', hsq, div_self]
      exact_mod_cast pow_ne_zero 2 (norm_ne_zero_iff.mpr hne)
    push_cast at hmul; exact eq_inv_of_mul_eq_one_right hmul
  rw [hchi]

/-- Continuity upgrade from a.e. equality on `(a, b)` to everywhere equality on `(a, b)`
for any measure `ν` assigning positive mass to every nonempty open subinterval `(u, v)`
(in particular, Lebesgue `volume`). -/
theorem continuousOn_eq_of_ae_eq_Ioo (ν : MeasureTheory.Measure ℝ)
    (hopen : ∀ u v : ℝ, u < v → ν (Set.Ioo u v) ≠ 0)
    {a b : ℝ} {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Ioo a b)) (hg : ContinuousOn g (Set.Ioo a b))
    (hae : f =ᵐ[ν.restrict (Set.Ioo a b)] g) :
    ∀ x ∈ Set.Ioo a b, f x = g x := by
  intro x hx
  by_contra hne
  have hcont : ContinuousAt (fun t => f t - g t) x :=
    (hf.sub hg).continuousAt (isOpen_Ioo.mem_nhds hx)
  have hne0 : f x - g x ≠ 0 := sub_ne_zero.mpr hne
  have hnhds : {t : ℝ | f t - g t ≠ 0} ∈ nhds x :=
    hcont.eventually (isOpen_ne.mem_nhds hne0)
  have hnhds2 : {t : ℝ | f t - g t ≠ 0} ∩ Set.Ioo a b ∈ nhds x :=
    Filter.inter_mem hnhds (isOpen_Ioo.mem_nhds hx)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hnhds2
  have hsub : Set.Ioo (x - δ) (x + δ) ⊆ {t : ℝ | f t ≠ g t} ∩ Set.Ioo a b := by
    intro t ht
    have ht_ball : t ∈ Metric.ball x δ := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hmem := hball ht_ball
    exact ⟨sub_ne_zero.mp hmem.1, hmem.2⟩
  have hzero : ν.restrict (Set.Ioo a b) {t : ℝ | f t ≠ g t} = 0 := by
    simpa [Filter.EventuallyEq] using MeasureTheory.ae_iff.mp hae
  rw [MeasureTheory.Measure.restrict_apply' measurableSet_Ioo] at hzero
  have hle : ν (Set.Ioo (x - δ) (x + δ)) ≤ 0 := by
    calc ν (Set.Ioo (x - δ) (x + δ))
        ≤ ν ({t : ℝ | f t ≠ g t} ∩ Set.Ioo a b) := MeasureTheory.measure_mono hsub
      _ = 0 := hzero
  exact hopen (x - δ) (x + δ) (by linarith) (le_antisymm hle zero_le)

/-- Lemma 6.1 derivation of the exposed-face identity from **a.e.** Cauchy identity
`F' =ᵐ Re(C ρ)` on `(a, b)` (eliminating the pointwise `hcauchy` premise!). -/
theorem exposed_face_from_ae_cauchy {ι : Type*} (B : Finset ι)
    (ν : MeasureTheory.Measure ℝ)
    (hopen : ∀ u v : ℝ, u < v → ν (Set.Ioo u v) ≠ 0)
    {a b lam : ℝ} (hab : a ≤ b)
    (F F' : ℝ → ℝ) (β ℓ intH : ι → ℝ) (Z : ι → Finset ℂ)
    (hF_cont : ContinuousOn F (Set.Icc a b))
    (hF'_cont : ContinuousOn F' (Set.Ioo a b))
    (hF_deriv : ∀ x ∈ Set.Ioo a b, HasDerivAt F (F' x) x)
    (hdisj : ∀ i ∈ B, ∀ z ∈ Z i, ∀ x ∈ Set.Icc a b, (x : ℂ) ≠ z)
    (hae_cauchy : F' =ᵐ[ν.restrict (Set.Ioo a b)]
      (fun x : ℝ => ∑ i ∈ B, β i * ∑ z ∈ Z i, (((x : ℂ) - z)⁻¹).re))
    (hInt : ∀ c : ℝ,
      (∀ x ∈ Set.Icc a b,
        F x = c + ∑ i ∈ B, β i * (ℓ i + ∑ z ∈ Z i, Real.log ‖(x : ℂ) - z‖)) →
      lam = c + ∑ i ∈ B, β i * intH i)
    (hZero : ∀ i ∈ B, intH i = 0) :
    ∀ x ∈ Set.Icc a b,
      F x = lam + ∑ i ∈ B, β i * (ℓ i + ∑ z ∈ Z i, Real.log ‖(x : ℂ) - z‖) := by
  have hC_cont : ContinuousOn (fun x : ℝ => ∑ i ∈ B, β i * ∑ z ∈ Z i, (((x : ℂ) - z)⁻¹).re)
      (Set.Ioo a b) := by
    refine continuousOn_finsetSum B fun i hi => ?_
    refine continuousOn_const.mul ?_
    refine continuousOn_finsetSum (Z i) fun z hz => ?_
    refine Complex.continuous_re.comp_continuousOn ?_
    refine ContinuousOn.inv₀ (Complex.continuous_ofReal.sub continuous_const).continuousOn ?_
    intro x hx
    exact sub_ne_zero.mpr (hdisj i hi z hz x ⟨le_of_lt hx.1, le_of_lt hx.2⟩)
  have hcauchy : ∀ x ∈ Set.Ioo a b,
      F' x = ∑ i ∈ B, β i * ∑ z ∈ Z i, (((x : ℂ) - z)⁻¹).re :=
    continuousOn_eq_of_ae_eq_Ioo ν hopen hF'_cont hC_cont hae_cauchy
  exact exposed_face_from_cauchy_identity B hab F F' β ℓ intH Z hF_cont hF_deriv hdisj
    hcauchy hInt hZero

#print axioms cauchy_chi_eq_sum_inv
#print axioms continuousOn_eq_of_ae_eq_Ioo
#print axioms exposed_face_from_ae_cauchy

end HolomorphicObstruction
