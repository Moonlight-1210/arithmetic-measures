import Mathlib.MeasureTheory.Group.GeometryOfNumbers
import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
Small lattice vectors for a real matrix and the determinant replacement estimate.
-/
noncomputable section
open MeasureTheory Matrix Module
open scoped Classical
namespace SmithEnergy
variable {n : ℕ}

lemma box (A : Matrix (Fin n) (Fin n) ℝ) (ha : A.det ≠ 0)
    {r : ℝ} (hr : 0 < r) (h : |A.det| < r^n) :
    ∃ z : Fin n → ℤ, z ≠ 0 ∧ ∀ i, |(A *ᵥ (fun j => (z j : ℝ))) i| ≤ r := by
  let b := Pi.basisFun ℝ (Fin n)
  let S := (Matrix.toLin' A) ⁻¹' Metric.closedBall 0 r
  have hsymm : ∀ x ∈ S, -x ∈ S := by
    simp [S,Metric.mem_closedBall,Matrix.mulVec_neg]
  have hconv : Convex ℝ S :=
    (convex_closedBall (0 : Fin n → ℝ) r).linear_preimage _
  have hv : volume (ZSpan.fundamentalDomain b) = 1 := by
    have he : Matrix.of b = (1 : Matrix (Fin n) (Fin n) ℝ) := by
      ext i j
      simp [b,Pi.basisFun_apply,Matrix.one_apply,Pi.single_apply,eq_comm]
    rw [ZSpan.volume_fundamentalDomain,he]; simp
  have hdet : LinearMap.det (toLin' A) ≠ 0 := by simpa using ha
  have hvol : volume (ZSpan.fundamentalDomain b) * 2 ^ finrank ℝ (Fin n → ℝ) < volume S := by
    have hp : 0 < |A.det| := abs_pos.mpr ha
    have hsmall : (2:ℝ)^n < |A.det|⁻¹ * (2*r)^n := by
      rw [mul_pow,lt_inv_mul_iff₀ hp]
      rw [mul_comm |A.det|]
      exact mul_lt_mul_of_pos_left h (by positivity)
    have e : finrank ℝ (Fin n → ℝ) = n := by simp
    rw [hv,one_mul,e,show volume S = _ from Measure.addHaar_preimage_linearMap volume hdet _,
      LinearMap.det_toLin',abs_inv,Real.volume_pi_closedBall _ hr.le,Fintype.card_fin,
      ← ENNReal.ofReal_mul (by positivity)]
    simpa [ENNReal.ofReal_pow (by norm_num : (0:ℝ) ≤ 2)] using
      (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr hsmall
  have : Countable (Submodule.span ℤ (Set.range b)).toAddSubgroup :=
    inferInstanceAs (Countable (Submodule.span ℤ (Set.range b)))
  obtain ⟨x,hx,hmem⟩ := exists_ne_zero_mem_lattice_of_measure_mul_two_pow_lt_measure
    (ZSpan.isAddFundamentalDomain' b volume) hsymm hconv hvol
  have hx' : (x : Fin n → ℝ) ∈ Submodule.span ℤ (Set.range b) := x.2
  have hrepr (i : Fin n) : ∃ z : ℤ, (z : ℝ) = (x : Fin n → ℝ) i := by
    simpa [b,Set.mem_range] using ((b.mem_span_iff_repr_mem ℤ _).mp hx' i)
  choose z hz using hrepr
  have he : (fun i => (z i : ℝ)) = (x : Fin n → ℝ) := funext hz
  refine ⟨z,?_,?_⟩
  · intro hf
    apply hx
    apply Subtype.ext
    rw [← he]
    ext i; simp [hf]
  rw [he]
  have hn : ‖A *ᵥ (x : Fin n → ℝ)‖ ≤ r := by
    simpa [S,Metric.mem_closedBall,Matrix.toLin'_apply] using hmem
  exact fun i => (Real.norm_eq_abs _).symm.le.trans ((norm_le_pi_norm _ i).trans hn)

lemma replacement (A : Matrix (Fin n) (Fin n) ℝ) (w z : Fin n → ℝ)
    (ha : A.det ≠ 0) (h : ∀ i, |(A.updateRow i w).det| ≤ |A.det|)
    {r : ℝ} (hr : 0 ≤ r) (hz : ∀ i, |(A *ᵥ z) i| ≤ r) :
    |z ⬝ᵥ w| ≤ n * r := by
  have he : A.det * (z ⬝ᵥ w) = ∑ i, (A *ᵥ z) i * (A.updateRow i w).det := by
    have h0 := Matrix.dotProduct_mulVec z Aᵀ (Aᵀ.cramer w)
    rw [Matrix.vecMul_transpose,Matrix.mulVec_cramer,det_transpose,dotProduct_smul,smul_eq_mul] at h0
    simpa only [dotProduct,Matrix.cramer_transpose_apply] using h0
  apply le_of_mul_le_mul_left _ (abs_pos.mpr ha)
  rw [← abs_mul,he]
  calc
    _ ≤ ∑ i, |(A *ᵥ z) i * (A.updateRow i w).det| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin n, r * |A.det| := Finset.sum_le_sum (fun i _ => by
      rw [abs_mul]; exact mul_le_mul (hz i) (h i) (abs_nonneg _) hr)
    _ = _ := by simp; ring

#print axioms box
#print axioms replacement
end SmithEnergy
