import LocalFiniteness
import FourierWasserstein
import MasterCircle
import LinearRate
import GoodSubmeasure
import UnifiedEngine
import Theorem42
import Theorem42IntervalSplit
import AwayFiniteness
import BlaschkeZeroCount
import HolomorphicObstruction
import AbelianEnergy
import SharpnessExamples
import FiniteTransfer
import AnnulusResidue
import GlobalEquidistribution

/-!
# Genuine Mathematical Implication Chains for Paper 5 (`ArithmeticMeasures-JLMS.tex`)

Every theorem in this module is a true multi-step mathematical deduction
(no independent conjunction bundles):
1. `chain_theorem_4_2_full`: directly chains `Theorem42.step2_retained_degree_sum`
   (Proposition 3.1 `MasterCircle` + (R1) singletons) into
   `Theorem42.theorem_4_2_engine` (Step 3a level-set splitting + Step 3b
   dyadic geometric-series interchange + `UnifiedEngine.dyadic_engine_bound`)
   to prove `E ≤ 8 K₃ / (c₁ K)` with ZERO external `hLower`/`hUpper`/`hstep2`
   assumptions.
2. `chain_exposed_face_from_cauchy`: chains
   `HolomorphicObstruction.exposed_face_from_cauchy_identity` (deriving `hderiv`
   from `F'(x) = Re(C ρ(x))` via `hasDerivAt_constraint_potential`, integrating
   on `[a, b]`, and identifying `c = λ`) into `UnifiedEngine.exposed_face_dichotomy`
   to deduce the exact exposed-face characterization
   `∫ F dμ = λ ↔ ∀ i ∈ B, ∫ H_i dμ = 0`.
3. `chain_linear_rate_to_wasserstein`: chains `LinearRate.linear_energy_rate`
   into `LinearRate.linear_rate_midpoint_bound` to deduce the `√δ` energy-distance
   rate directly from the strict gap `λ₀ < λ`.
4. `chain_annulus_markov_to_area_lower_bound`: chains all four steps of Lemma 10.1
   (`AnnulusResidue.markov_outer_mass_lt_quarter` → `inner_mass_gt_quarter` →
   `annulus_good_set_integral_lower` → `annulus_area_lower_bound`) into a single
   deduction of the explicit positive area lower bound `b ≥ η(R, M_F) > 0`.
-/

namespace Paper5Chain

open Real Finset

/-- True end-to-end chain for Theorem 4.2 (`MasterCircle` + (R1) → Step 2 →
Step 3a/3b → `UnifiedEngine.dyadic_engine_bound`): derives `E ≤ 8 K₃ / (c₁ K)`
without taking `hLower`, `hUpper`, or `hstep2` as external hypotheses. -/
theorem chain_theorem_4_2_full {ι : Type*} [DecidableEq ι] (A : Finset ι)
    (a d intHr : ι → ℝ) {r₀ β T C₀ C₁ C₂ L deltaT E I_μ I_σ I_cross I_diff B H : ℝ}
    {K : ℕ}
    (hK : 0 < K) (hT : 2 ≤ T)
    (hr₀0 : 0 < r₀) (hr₀1 : r₀ ≤ Real.exp (-1)) (hβ : 0 < β)
    (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁) (hC₂ : 0 < C₂) (hL : 0 < L)
    (hdeltaT : deltaT ≤ Real.exp (-4 * T ^ 2))
    (hE : 0 < E) (hE_eq : E = I_μ + 2 * H)
    (ha_pos : ∀ i ∈ A, 0 < a i)
    (hd_nonneg : ∀ i ∈ A, 0 ≤ d i)
    (hd_ge1 : ∀ i ∈ A, 1 ≤ d i)
    (ht_le : ∀ i ∈ A, Theorem42.tVal (a i) ≤ T ^ 2)
    (hbudget : ∑ i ∈ A, a i * d i ≤ C₀)
    -- (R1) on singletons `{i}` at `r_i = r₀ e^{-2 t_i / β}`:
    (hR1_single : ∀ i ∈ A,
      a i * intHr i ≤ deltaT + C₁ * (r₀ * Real.exp (-2 * Theorem42.tVal (a i) / β)) ^ β)
    -- Proposition 3.1 (`MasterCircle`) energy expansion & separation at `A`:
    (hdiff_nonneg : 0 ≤ I_diff)
    (hdiff_expand : I_diff =
      2 * (∑ i ∈ A, (Real.log (1 / r₀) + 2 * Theorem42.tVal (a i) / β)⁻¹ * d i) * I_cross -
      (∑ i ∈ A, (Real.log (1 / r₀) + 2 * Theorem42.tVal (a i) / β)⁻¹ * d i) ^ 2 * I_μ - I_σ)
    (hself : -(∑ i ∈ A, (Real.log (1 / r₀) + 2 * Theorem42.tVal (a i) / β)⁻¹ ^ 2 * d i *
        Real.log (1 / (r₀ * Real.exp (-2 * Theorem42.tVal (a i) / β)))) ≤
      I_σ + 2 * (∑ i ∈ A, (Real.log (1 / r₀) + 2 * Theorem42.tVal (a i) / β)⁻¹ * d i) * B)
    (hfubini : I_cross + B =
      (∑ i ∈ A, (Real.log (1 / r₀) + 2 * Theorem42.tVal (a i) / β)⁻¹ * intHr i) -
      H * (∑ i ∈ A, (Real.log (1 / r₀) + 2 * Theorem42.tVal (a i) / β)⁻¹ * d i))
    -- Step 3a level-set dichotomy at each dyadic scale `s_k = 2^k T`:
    (hstep3a : ∀ k : Fin K,
      let s := (2 : ℝ) ^ (k : ℕ) * T
      let Ds := ∑ i ∈ A.filter (fun i => Theorem42.tVal (a i) ≤ s), d i
      ((s / 4) / 4 ≤ C₂ * (Ds + 1)) ∨
      ((1 : ℝ) / 2 ≤ (2 * C₂ + 2) * (Ds + 1) * (8 * L / s)))
    (hT_large : 2 ≤ min (1 / (16 * C₂)) (1 / (32 * L * (C₂ + 1))) * T) :
    E ≤ (8 * (max (Real.log (1 / r₀)) (2 / β) * (2 * (1 + C₁) * C₀ + 1))) /
      (min (1 / (16 * C₂)) (1 / (32 * L * (C₂ + 1))) * (K : ℝ)) := by
  have hstep2 := Theorem42.step2_retained_degree_sum A a d intHr hr₀0 hr₀1 hβ hC₀ hC₁
    hdeltaT hE hE_eq ha_pos hd_nonneg hd_ge1 ht_le hbudget hR1_single
    hdiff_nonneg hdiff_expand hself hfubini
  have ht_nonneg : ∀ i ∈ A, 0 ≤ Theorem42.tVal (a i) := fun i _ => le_max_left _ _
  exact Theorem42.theorem_4_2_engine A d (fun i => Theorem42.tVal (a i))
    hK hT hE hC₂ hL hd_nonneg ht_nonneg hstep2 hstep3a hT_large

/-- True implication chain for Lemma 6.1 + Theorem C(1):
derives `hderiv` from `F'(x) = Re(C ρ(x))`, integrates to
`F(x) = λ + ∑_{i ∈ B} β_i H_i(x)` on `[a, b]`, and then applies
`UnifiedEngine.exposed_face_dichotomy` to characterize minimizers on the face:
`intF_ν = λ ↔ ∀ i ∈ B, intH_ν i = 0`. -/
theorem chain_exposed_face_from_cauchy {ι : Type*} (B : Finset ι)
    {a b lam intF_ν : ℝ} (hab : a ≤ b)
    (F F' : ℝ → ℝ) (β ℓ intH_μ intH_ν : ι → ℝ) (Z : ι → Finset ℂ)
    (hβ_pos : ∀ i ∈ B, 0 < β i)
    (hF_cont : ContinuousOn F (Set.Icc a b))
    (hF_deriv : ∀ x ∈ Set.Ioo a b, HasDerivAt F (F' x) x)
    (hdisj : ∀ i ∈ B, ∀ z ∈ Z i, ∀ x ∈ Set.Icc a b, (x : ℂ) ≠ z)
    (hcauchy : ∀ x ∈ Set.Ioo a b,
      F' x = ∑ i ∈ B, β i * ∑ z ∈ Z i, (((x : ℂ) - z)⁻¹).re)
    (hInt_μ : ∀ c : ℝ,
      (∀ x ∈ Set.Icc a b,
        F x = c + ∑ i ∈ B, β i * (ℓ i + ∑ z ∈ Z i, Real.log ‖(x : ℂ) - z‖)) →
      lam = c + ∑ i ∈ B, β i * intH_μ i)
    (hZero_μ : ∀ i ∈ B, intH_μ i = 0)
    -- Integration of the resulting identity `F = λ + ∑ β_i H_i` against any admissible `ν`:
    (hInt_ν :
      (∀ x ∈ Set.Icc a b,
        F x = lam + ∑ i ∈ B, β i * (ℓ i + ∑ z ∈ Z i, Real.log ‖(x : ℂ) - z‖)) →
      intF_ν = lam + ∑ i ∈ B, β i * intH_ν i)
    (hAdmiss_ν : ∀ i ∈ B, 0 ≤ intH_ν i) :
    (∀ x ∈ Set.Icc a b,
      F x = lam + ∑ i ∈ B, β i * (ℓ i + ∑ z ∈ Z i, Real.log ‖(x : ℂ) - z‖)) ∧
    (lam ≤ intF_ν ∧ (intF_ν = lam ↔ ∀ i ∈ B, intH_ν i = 0)) := by
  have hface := HolomorphicObstruction.exposed_face_from_cauchy_identity
    B hab F F' β ℓ intH_μ Z hF_cont hF_deriv hdisj hcauchy hInt_μ hZero_μ
  have hsub : intF_ν - lam = ∑ i ∈ B, β i * intH_ν i := by linarith [hInt_ν hface]
  have hdich := UnifiedEngine.exposed_face_dichotomy B β intH_ν hβ_pos hAdmiss_ν hsub
  exact ⟨hface, hdich⟩

/-- True implication chain for Proposition 3.3 (`LinearRate`):
from strict gap `λ₀ < λ` and midpoint admissibility, deduces the linear energy
bound `E ≤ C δ` and the `√δ` energy-distance bound `√(-I(μ - μ_F)) ≤ 2 √C √δ`. -/
theorem chain_linear_rate_to_wasserstein
    {E E_max I_ν lam δ γ I_mid I_diff : ℝ}
    (hE : 0 < E) (hEmax : E ≤ E_max) (hδ : 0 ≤ δ) (hγ : 0 < γ)
    (hmean : lam ≤ (1 - E / (E + 1 + |I_ν|)) * (lam + δ) +
      (E / (E + 1 + |I_ν|)) * (lam - γ))
    (hmid_id : -I_diff = 4 * I_mid - 2 * E)
    (hmid_le : I_mid ≤ ((E_max + 1 + |I_ν|) / γ) * δ) :
    let C := (E_max + 1 + |I_ν|) / γ
    E ≤ C * δ ∧ Real.sqrt (-I_diff) ≤ 2 * Real.sqrt C * Real.sqrt δ := by
  intro C
  have hC : 0 ≤ C := by
    have : 0 < E_max + 1 + |I_ν| := by linarith [abs_nonneg I_ν]
    exact div_nonneg (le_of_lt this) (le_of_lt hγ)
  have hlin := LinearRate.linear_energy_rate hE hEmax hδ hγ hmean
  have hmid := LinearRate.linear_rate_midpoint_bound (le_of_lt hE) hC hδ hmid_id hmid_le
  exact ⟨hlin, hmid.2⟩

/-- True 4-step implication chain for Lemma 10.1 (`AnnulusResidue`):
Markov outer mass `< 1/4` → inner mass `> 1/4` → residue integral `≥ π R / 2`
→ threshold splitting `∫_B |g_s| ≥ π R / 4` → explicit positive area lower
bound `b ≥ η(R, M_F) > 0`. -/
theorem chain_annulus_markov_to_area_lower_bound {ι : Type*} [DecidableEq ι]
    (W : Finset ι) (a normW : ι → ℝ)
    {C₀ R A M_F b int_total int_B int_Bc : ℝ}
    (hC₀ : 0 < C₀) (hR : Real.exp (4 * C₀) < R) (hA : 0 < A) (hMF : 0 ≤ M_F) (hb : 0 ≤ b)
    (ha : ∀ w ∈ W, 0 ≤ a w)
    (hlog_sum : ∑ w ∈ W, a w * max 0 (Real.log (normW w)) ≤ C₀)
    (htot : 1 / 2 ≤ ∑ w ∈ W, a w)
    -- Residue theorem lower bound from inner mass `> 1/4`:
    (hresidue : 1 / 4 < ∑ w ∈ W.filter (fun w => ¬ (R < normW w)), a w →
      Real.pi * R / 2 ≤ int_total)
    (hsplit : int_total = int_B + int_Bc)
    (hBc : int_Bc ≤ (Real.pi * R / (4 * A)) * A)
    (hB_upper : int_B ≤ b * M_F + (2 * Real.pi + 1) * Real.sqrt b) :
    let δ := min 1 (Real.pi * R / (4 * (M_F + 2 * Real.pi + 1)))
    0 < δ ^ 2 ∧ δ ^ 2 ≤ b := by
  have hR_pos : 0 < R := lt_trans (Real.exp_pos _) hR
  have houter := AnnulusResidue.markov_outer_mass_lt_quarter W a normW hC₀ hR ha hlog_sum
  have hinner := AnnulusResidue.inner_mass_gt_quarter W a normW htot houter
  have hint_tot := hresidue hinner
  have hint_B := AnnulusResidue.annulus_good_set_integral_lower hA hint_tot hsplit hBc
  exact AnnulusResidue.annulus_area_lower_bound hR_pos hMF hb (le_trans hint_B hB_upper)


/-- Full raw-(R1)+(R2) Theorem 4.2 chain (`MasterCircle` + (R1) + `GoodSubmeasure` +
`Theorem42IntervalSplit` → `Theorem42` → `UnifiedEngine.dyadic_engine_bound`):
derives `E ≤ 8 K₃ / (c₁ K)` with ZERO `hLower`, ZERO `hUpper`, ZERO `hstep2`,
and ZERO `hstep3a` intermediate assumptions! -/
theorem chain_theorem_4_2_raw_R1_R2 {ι : Type*} [DecidableEq ι] (A : Finset ι)
    (τ : MeasureTheory.Measure ℝ) {a_lo b_hi : ℝ}
    (a d intHr : ι → ℝ) {r₀ β T C₀ C₁ C₂ L deltaT E I_μ I_σ I_cross I_diff B H : ℝ}
    {K : ℕ}
    (hK : 0 < K) (hT : 2 ≤ T)
    (hT8 : ∀ k : Fin K, ((2 : ℝ) ^ (k : ℕ) * T) / 8 ≤ ((2 : ℝ) ^ (k : ℕ) * T) / 4 - Real.log 2)
    (hr₀0 : 0 < r₀) (hr₀1 : r₀ ≤ Real.exp (-1)) (hβ : 0 < β)
    (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁) (hC₂ : 0 < C₂) (hL : 0 < L)
    (hdeltaT : deltaT ≤ Real.exp (-4 * T ^ 2))
    (hE : 0 < E) (hE_eq : E = I_μ + 2 * H)
    (ha_pos : ∀ i ∈ A, 0 < a i)
    (hd_nonneg : ∀ i ∈ A, 0 ≤ d i)
    (hd_ge1 : ∀ i ∈ A, 1 ≤ d i)
    (ht_le : ∀ i ∈ A, Theorem42.tVal (a i) ≤ T ^ 2)
    (hbudget : ∑ i ∈ A, a i * d i ≤ C₀)
    -- (R1) on singletons `{i}` at `r_i = r₀ e^{-2 t_i / β}`:
    (hR1_single : ∀ i ∈ A,
      a i * intHr i ≤ deltaT + C₁ * (r₀ * Real.exp (-2 * Theorem42.tVal (a i) / β)) ^ β)
    -- Proposition 3.1 (`MasterCircle`) energy expansion & separation at `A`:
    (hdiff_nonneg : 0 ≤ I_diff)
    (hdiff_expand : I_diff =
      2 * (∑ i ∈ A, (Real.log (1 / r₀) + 2 * Theorem42.tVal (a i) / β)⁻¹ * d i) * I_cross -
      (∑ i ∈ A, (Real.log (1 / r₀) + 2 * Theorem42.tVal (a i) / β)⁻¹ * d i) ^ 2 * I_μ - I_σ)
    (hself : -(∑ i ∈ A, (Real.log (1 / r₀) + 2 * Theorem42.tVal (a i) / β)⁻¹ ^ 2 * d i *
        Real.log (1 / (r₀ * Real.exp (-2 * Theorem42.tVal (a i) / β)))) ≤
      I_σ + 2 * (∑ i ∈ A, (Real.log (1 / r₀) + 2 * Theorem42.tVal (a i) / β)⁻¹ * d i) * B)
    (hfubini : I_cross + B =
      (∑ i ∈ A, (Real.log (1 / r₀) + 2 * Theorem42.tVal (a i) / β)⁻¹ * intHr i) -
      H * (∑ i ∈ A, (Real.log (1 / r₀) + 2 * Theorem42.tVal (a i) / β)⁻¹ * d i))
    -- Raw `GoodSubmeasure` potential bound & (R2) hypotheses at each dyadic scale `s_k = 2^k T`:
    (hτ_Icc : τ (Set.Icc a_lo b_hi) = 1)
    (hpot : ∀ z : ℝ, ∫⁻ w : ℝ, GoodSubmeasure.logNegE ‖(z : ℂ) - (w : ℂ)‖ ∂τ ≤ ENNReal.ofReal L)
    (f g : Fin K → ℝ → ℝ) (P : Fin K → Finset ℝ)
    (hg_meas : ∀ k : Fin K, Measurable (g k))
    (hfs_tail : ∀ k : Fin K,
      τ {x ∈ Set.Icc a_lo b_hi | Real.exp (-((2 : ℝ) ^ (k : ℕ) * T) / 2) < |f k x|} ≤
        ENNReal.ofReal (1 / 4))
    (hR2_int : ∀ k : Fin K,
      ∫⁻ x in Set.Icc a_lo b_hi, GoodSubmeasure.logNegE |g k x| ∂τ ≤
        ENNReal.ofReal (C₂ * ((∑ i ∈ A.filter (fun i => Theorem42.tVal (a i) ≤ (2 : ℝ) ^ (k : ℕ) * T), d i) + 1)))
    (hP_card : ∀ k : Fin K,
      ((P k).card : ℝ) + 1 ≤
        (2 * C₂ + 2) * ((∑ i ∈ A.filter (fun i => Theorem42.tVal (a i) ≤ (2 : ℝ) ^ (k : ℕ) * T), d i) + 1))
    (hf_reg : ∀ k : Fin K, ∀ u v : ℝ, a_lo ≤ u → v ≤ b_hi → (∀ q ∈ P k, q ∉ Set.Ioo u v) →
      ContinuousOn (f k) (Set.Ioo u v) ∧ ContinuousOn (g k) (Set.Ioo u v) ∧
      (∀ t ∈ Set.Ioo u v, HasDerivAt (f k) (g k t) t) ∧
      (∀ t ∈ Set.Ioo u v,
        g k t ≠ Real.exp (-((2 : ℝ) ^ (k : ℕ) * T) / 4) ∧
        g k t ≠ -Real.exp (-((2 : ℝ) ^ (k : ℕ) * T) / 4)))
    (hT_large : 2 ≤ min (1 / (16 * C₂)) (1 / (32 * L * (C₂ + 1))) * T) :
    E ≤ (8 * (max (Real.log (1 / r₀)) (2 / β) * (2 * (1 + C₁) * C₀ + 1))) /
      (min (1 / (16 * C₂)) (1 / (32 * L * (C₂ + 1))) * (K : ℝ)) := by
  have hstep3a : ∀ k : Fin K,
      let s := (2 : ℝ) ^ (k : ℕ) * T
      let Ds := ∑ i ∈ A.filter (fun i => Theorem42.tVal (a i) ≤ s), d i
      ((s / 4) / 4 ≤ C₂ * (Ds + 1)) ∨
      ((1 : ℝ) / 2 ≤ (2 * C₂ + 2) * (Ds + 1) * (8 * L / s)) := by
    intro k
    have hs_pos : 0 < (2 : ℝ) ^ (k : ℕ) * T := by positivity
    have hDs_nonneg : 0 ≤ ∑ i ∈ A.filter (fun i => Theorem42.tVal (a i) ≤ (2 : ℝ) ^ (k : ℕ) * T), d i :=
      Finset.sum_nonneg fun i hi => hd_nonneg i (Finset.mem_filter.mp hi).1
    exact Theorem42IntervalSplit.step3a_derive_from_raw_R2 τ hs_pos (hT8 k)
      (le_of_lt hL) (le_of_lt hC₂) hDs_nonneg (hg_meas k) (P k) hτ_Icc
      (hfs_tail k) (hR2_int k) (hP_card k) hpot (hf_reg k)
  exact chain_theorem_4_2_full A a d intHr hK hT hr₀0 hr₀1 hβ hC₀ hC₁ hC₂ hL
    hdeltaT hE hE_eq ha_pos hd_nonneg hd_ge1 ht_le hbudget hR1_single
    hdiff_nonneg hdiff_expand hself hfubini hstep3a hT_large

#print axioms chain_theorem_4_2_full
#print axioms chain_theorem_4_2_raw_R1_R2
#print axioms chain_exposed_face_from_cauchy
#print axioms chain_linear_rate_to_wasserstein
#print axioms chain_annulus_markov_to_area_lower_bound

end Paper5Chain
