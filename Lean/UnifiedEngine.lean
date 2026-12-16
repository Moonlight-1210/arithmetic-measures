import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

/-!
# Unified multiscale engine, midpoint bound, and exposed-face dichotomy

Formalizes three structural theorems from Sections 4 and 6 of
*Arithmetic measures under logarithmic constraints: rigidity, exposed faces
and the trace problem*:
1. **Corollary 4.3 (`cor:midpoint`)**: The midpoint energy-difference identity
   `-I(μ₁ - μ₂) + 2(I(μ₁) + 2 H₁) + 2(I(μ₂) + 2 H₂) = 4(I((μ₁ + μ₂)/2) + H₁ + H₂)`
   and resulting bound `-I(μ₁ - μ₂) ≤ 4(I((μ₁ + μ₂)/2) + H₁ + H₂)`.
2. **Theorem 4.2 (`thm:engine`) dyadic termination**: If dyadic scales `s_k > 0`
   (`k = 0, ..., K - 1`) satisfy `c₁ s_k ≤ D_k` and `∑_{k < K} D_k / s_k ≤ C / E`
   with `E > 0`, `c₁ > 0`, `K ≥ 1`, then `E ≤ C / (c₁ K)`.
3. **Theorem C (`thm:faces`), Alternative (1)**: If `F = λ + ∑_{i ∈ B} β_i H_i`
   with `β_i > 0` and `∫ H_i dμ ≥ 0`, then `∫ F dμ ≥ λ`, with equality iff
   `∫ H_i dμ = 0` for every `i ∈ B`.
-/

namespace UnifiedEngine

open Finset

/-- Midpoint energy-difference identity (Corollary 4.3):
with `I_mid = (1/4) I₁ + (1/2) I₁₂ + (1/4) I₂` and `negDiff = 2 I₁₂ - I₁ - I₂ = -I(μ₁ - μ₂)`,
we have `negDiff + 2(I₁ + 2 H₁) + 2(I₂ + 2 H₂) = 4(I_mid + H₁ + H₂)`. -/
theorem midpoint_energy_identity (I₁ I₂ I₁₂ H₁ H₂ : ℝ) :
    let I_mid := (1 / 4) * I₁ + (1 / 2) * I₁₂ + (1 / 4) * I₂
    let negDiff := 2 * I₁₂ - I₁ - I₂
    negDiff + 2 * (I₁ + 2 * H₁) + 2 * (I₂ + 2 * H₂) = 4 * (I_mid + H₁ + H₂) := by
  dsimp only
  ring

/-- Corollary 4.3 (`cor:midpoint`): if `I(μ₁) + 2 H₁ ≥ 0` and `I(μ₂) + 2 H₂ ≥ 0`,
then `-I(μ₁ - μ₂) ≤ 4 (I((μ₁ + μ₂)/2) + H₁ + H₂)`. -/
theorem midpoint_energy_bound {I₁ I₂ I₁₂ H₁ H₂ : ℝ}
    (hE₁ : 0 ≤ I₁ + 2 * H₁) (hE₂ : 0 ≤ I₂ + 2 * H₂) :
    2 * I₁₂ - I₁ - I₂ ≤ 4 * (((1 / 4) * I₁ + (1 / 2) * I₁₂ + (1 / 4) * I₂) + H₁ + H₂) := by
  have hid := midpoint_energy_identity I₁ I₂ I₁₂ H₁ H₂
  dsimp only at hid
  linarith

/-- Uniqueness from midpoint zero energy: if `I(μ₁) = 0`, `I(μ₂) = 0`, and
`I((μ₁ + μ₂)/2) = 0`, then `-I(μ₁ - μ₂) = 0`. -/
theorem midpoint_uniqueness_energy {I₁ I₂ I₁₂ : ℝ}
    (h1 : I₁ = 0) (h2 : I₂ = 0)
    (hmid : (1 / 4) * I₁ + (1 / 2) * I₁₂ + (1 / 4) * I₂ = 0) :
    2 * I₁₂ - I₁ - I₂ = 0 := by
  linarith

/-- Dyadic multiscale termination step (Theorem 4.2):
if `K ≥ 1` scales satisfy `s k > 0`, `c₁ * s k ≤ D k`, and
`∑ k : Fin K, D k / s k ≤ C / E` with `E > 0` and `c₁ > 0`,
then `E ≤ C / (c₁ * K)`. -/
theorem dyadic_engine_bound {K : ℕ} (hK : 0 < K) {c₁ C E : ℝ}
    (hc₁ : 0 < c₁) (hE : 0 < E)
    (s D : Fin K → ℝ)
    (hs : ∀ k, 0 < s k)
    (hLower : ∀ k, c₁ * s k ≤ D k)
    (hUpper : ∑ k : Fin K, D k / s k ≤ C / E) :
    E ≤ C / (c₁ * (K : ℝ)) := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hterm : ∀ k : Fin K, c₁ ≤ D k / s k := fun k => (le_div_iff₀ (hs k)).mpr (hLower k)
  have hsum_ge : (K : ℝ) * c₁ ≤ ∑ k : Fin K, D k / s k := by
    calc (K : ℝ) * c₁ = ∑ _k : Fin K, c₁ := by simp [Finset.sum_const]
      _ ≤ ∑ k : Fin K, D k / s k := Finset.sum_le_sum fun k _ => hterm k
  have hchain : (K : ℝ) * c₁ ≤ C / E := le_trans hsum_ge hUpper
  have hmul : (K : ℝ) * c₁ * E ≤ C := (le_div_iff₀ hE).mp hchain
  rw [le_div_iff₀ (mul_pos hc₁ hK_pos)]
  linarith

/-- Exposed-face characterization (Theorem C, Alternative (1)):
if `∫ F dμ - λ = ∑_{i ∈ B} β_i * h_i` with `β_i > 0` and `h_i ≥ 0` for all `i ∈ B`,
then `∫ F dμ ≥ λ`, with equality iff `h_i = 0` for every `i ∈ B`. -/
theorem exposed_face_dichotomy {ι : Type*} (B : Finset ι)
    (β h : ι → ℝ) (hβ : ∀ i ∈ B, 0 < β i) (hh : ∀ i ∈ B, 0 ≤ h i)
    {intF lam : ℝ} (hEq : intF - lam = ∑ i ∈ B, β i * h i) :
    lam ≤ intF ∧ (intF = lam ↔ ∀ i ∈ B, h i = 0) := by
  have hnonneg : ∀ i ∈ B, 0 ≤ β i * h i := fun i hi =>
    mul_nonneg (le_of_lt (hβ i hi)) (hh i hi)
  have hsum_nonneg : 0 ≤ ∑ i ∈ B, β i * h i := Finset.sum_nonneg hnonneg
  constructor
  · linarith
  · constructor
    · intro hFl i hi
      have hsum0 : ∑ j ∈ B, β j * h j = 0 := by linarith
      have hterm0 : β i * h i = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsum0 i hi
      rcases mul_eq_zero.mp hterm0 with hβ0 | hh0
      · exact absurd hβ0 (ne_of_gt (hβ i hi))
      · exact hh0
    · intro hall
      have hsum0 : ∑ i ∈ B, β i * h i = 0 :=
        Finset.sum_eq_zero fun i hi => by rw [hall i hi, mul_zero]
      linarith

#print axioms midpoint_energy_identity
#print axioms midpoint_energy_bound
#print axioms midpoint_uniqueness_energy
#print axioms dyadic_engine_bound
#print axioms exposed_face_dichotomy

end UnifiedEngine
