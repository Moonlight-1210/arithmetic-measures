import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-!
# Master Circle-Regularization Inequality (Proposition 3.1)

Formalizes Proposition 3.1 (`prop:master`, equations (3.1)–(3.2)) of
*Arithmetic measures under logarithmic constraints: rigidity, exposed faces
and the trace problem*:
- `two_M_B_eq_sum`: the double-sum identity
  `2 M B = ∑_{i, j ∈ S} w_i w_j (d_j ℓ_i + d_i ℓ_j)`.
- `circle_self_energy_bound`: equation (3.1),
  `I(σ) + 2 M B ≥ -∑_{i ∈ S} w_i² d_i log(1 / r_i)`.
- `master_circle_inequality`: equation (3.2), including the exact cancellation
  of `-2 H M²` against `-M² I(μ)` to produce `-M² E(μ, H) = -M² (I(μ) + 2 H)`.
- `master_single_constraint`: the `M = 1, H = 0` specialization used in
  Lemma 5.1 (`lem:away-finite`) with `w_i = 1 / d_i`.
-/

namespace MasterCircle

open Real Finset

/-- Algebraic identity `2 M B = ∑_{i ∈ S} ∑_{j ∈ S} w_i w_j (d_j ℓ_i + d_i ℓ_j)`
where `M = ∑_{i ∈ S} w_i d_i` and `B = ∑_{i ∈ S} w_i ℓ_i`. -/
theorem two_M_B_eq_sum {ι : Type*} (S : Finset ι) (w d ℓ : ι → ℝ) :
    2 * (∑ i ∈ S, w i * d i) * (∑ j ∈ S, w j * ℓ j) =
      ∑ i ∈ S, ∑ j ∈ S, w i * w j * (d j * ℓ i + d i * ℓ j) := by
  have h1 : ∑ i ∈ S, ∑ j ∈ S, w i * w j * (d j * ℓ i + d i * ℓ j) =
      (∑ i ∈ S, ∑ j ∈ S, (w i * ℓ i) * (w j * d j)) +
      (∑ i ∈ S, ∑ j ∈ S, (w i * d i) * (w j * ℓ j)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [h1, ← Finset.sum_mul_sum, ← Finset.sum_mul_sum]
  ring

/-- Equation (3.1) of Proposition 3.1 (`eq:circle-self`):
if the block energies `C i j` of `σ = ∑_{i ∈ S} w_i ∑_{z ∈ Z_i} ω_{z, r_i}`
satisfy the off-diagonal separation bound (1.1) and the diagonal separation +
circle self-energy bound (1.2), then
`I(σ) + 2 M B ≥ -∑_{i ∈ S} w_i² d_i log(1 / r_i)`. -/
theorem circle_self_energy_bound {ι : Type*} [DecidableEq ι] (S : Finset ι)
    (w d ℓ r : ι → ℝ) (C : ι → ι → ℝ)
    (hw : ∀ i ∈ S, 0 ≤ w i)
    (hr : ∀ i ∈ S, 0 < r i)
    (hoff : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → -(d j * ℓ i + d i * ℓ j) ≤ C i j)
    (hdiag : ∀ i ∈ S, -2 * d i * ℓ i + d i * Real.log (r i) ≤ C i i) :
    -(∑ i ∈ S, w i ^ 2 * d i * Real.log (1 / r i)) ≤
      (∑ i ∈ S, ∑ j ∈ S, w i * w j * C i j) +
        2 * (∑ i ∈ S, w i * d i) * (∑ j ∈ S, w j * ℓ j) := by
  rw [two_M_B_eq_sum]
  have hlog : ∀ i ∈ S, -(w i ^ 2 * d i * Real.log (1 / r i)) = w i ^ 2 * d i * Real.log (r i) := by
    intro i hi
    rw [one_div, Real.log_inv]
    ring
  have hsum_neg : -(∑ i ∈ S, w i ^ 2 * d i * Real.log (1 / r i)) =
      ∑ i ∈ S, w i ^ 2 * d i * Real.log (r i) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i hi => hlog i hi
  rw [hsum_neg]
  have hcombine :
      (∑ i ∈ S, ∑ j ∈ S, w i * w j * C i j) +
        (∑ i ∈ S, ∑ j ∈ S, w i * w j * (d j * ℓ i + d i * ℓ j)) =
      ∑ i ∈ S, ∑ j ∈ S, w i * w j * (C i j + (d j * ℓ i + d i * ℓ j)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [hcombine]
  refine Finset.sum_le_sum fun i hi => ?_
  have hsplit :
      ∑ j ∈ S, w i * w j * (C i j + (d j * ℓ i + d i * ℓ j)) =
        w i * w i * (C i i + (d i * ℓ i + d i * ℓ i)) +
          ∑ j ∈ S.erase i, w i * w j * (C i j + (d j * ℓ i + d i * ℓ j)) := by
    rw [← Finset.add_sum_erase _ _ hi]
  rw [hsplit]
  have hdiag_term : w i ^ 2 * d i * Real.log (r i) ≤
      w i * w i * (C i i + (d i * ℓ i + d i * ℓ i)) := by
    have h1 : d i * Real.log (r i) ≤ C i i + (d i * ℓ i + d i * ℓ i) := by
      linarith [hdiag i hi]
    have hwi2 : 0 ≤ w i * w i := mul_self_nonneg (w i)
    calc w i ^ 2 * d i * Real.log (r i)
        = (w i * w i) * (d i * Real.log (r i)) := by ring
      _ ≤ (w i * w i) * (C i i + (d i * ℓ i + d i * ℓ i)) :=
          mul_le_mul_of_nonneg_left h1 hwi2
  have hoff_sum : 0 ≤ ∑ j ∈ S.erase i, w i * w j * (C i j + (d j * ℓ i + d i * ℓ j)) := by
    refine Finset.sum_nonneg fun j hj => ?_
    have hjS : j ∈ S := Finset.mem_of_mem_erase hj
    have hne : i ≠ j := (Finset.ne_of_mem_erase hj).symm
    have h1 : 0 ≤ C i j + (d j * ℓ i + d i * ℓ j) := by
      linarith [hoff i hi j hjS hne]
    exact mul_nonneg (mul_nonneg (hw i hi) (hw j hjS)) h1
  have _ := hr i hi
  linarith

/-- Equation (3.2) of Proposition 3.1 (`eq:master`):
combining `0 ≤ -I(M μ - σ) = 2 M I(μ, σ) - M² I(μ) - I(σ)`, equation (3.1),
and the Fubini identity `I(μ, σ) + B = ∑ w_i ∫ H_i^{r_i}(·; H) dμ - H M`
cancels `-2 H M²` against `-M² I(μ)` to yield `-M² (I(μ) + 2 H)`. -/
theorem master_circle_inequality {ι : Type*} (S : Finset ι)
    (w d r intHr : ι → ℝ)
    {M B H I_μ I_σ I_cross I_diff : ℝ}
    (hM_nonneg : 0 ≤ M)
    (hdiff_nonneg : 0 ≤ I_diff)
    (hdiff_expand : I_diff = 2 * M * I_cross - M ^ 2 * I_μ - I_σ)
    (hself : -(∑ i ∈ S, w i ^ 2 * d i * Real.log (1 / r i)) ≤ I_σ + 2 * M * B)
    (hfubini : I_cross + B = (∑ i ∈ S, w i * intHr i) - H * M) :
    0 ≤ I_diff ∧
      I_diff ≤ 2 * M * (∑ i ∈ S, w i * intHr i) +
        (∑ i ∈ S, w i ^ 2 * d i * Real.log (1 / r i)) -
        M ^ 2 * (I_μ + 2 * H) := by
  refine ⟨hdiff_nonneg, ?_⟩
  have h1 : I_diff ≤ 2 * M * (I_cross + B) +
      (∑ i ∈ S, w i ^ 2 * d i * Real.log (1 / r i)) - M ^ 2 * I_μ := by
    linarith
  rw [hfubini] at h1
  have _ := hM_nonneg
  linarith

/-- Single-constraint `M = 1, H = 0` specialization of Proposition 3.1
with weight `w = 1 / d` and `intHr = 0` (used in Lemma 5.1):
`0 ≤ -I(μ - σ_i) ≤ d⁻¹ log(1 / r) - I(μ)`. -/
theorem master_single_constraint {d r I_μ I_σ I_cross I_diff : ℝ}
    (hd : 0 < d) (hr : 0 < r)
    (hdiff_nonneg : 0 ≤ I_diff)
    (hdiff_expand : I_diff = 2 * I_cross - I_μ - I_σ)
    (hself : -((1 / d) ^ 2 * d * Real.log (1 / r)) ≤ I_σ + 2 * (1 / d * 0))
    (hfubini : I_cross = 0) :
    0 ≤ I_diff ∧ I_diff ≤ d⁻¹ * Real.log (1 / r) - I_μ := by
  have hsimp : (1 / d) ^ 2 * d * Real.log (1 / r) = d⁻¹ * Real.log (1 / r) := by
    have hd0 : d ≠ 0 := ne_of_gt hd
    field_simp
  have _ := hr
  refine ⟨hdiff_nonneg, ?_⟩
  linarith

#print axioms two_M_B_eq_sum
#print axioms circle_self_energy_bound
#print axioms master_circle_inequality
#print axioms master_single_constraint

end MasterCircle
