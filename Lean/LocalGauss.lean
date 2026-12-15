import LocalRoots
import Mathlib.Analysis.Polynomial.Norm
import Mathlib.Analysis.Normed.Ring.Ultra
import Mathlib.RingTheory.Polynomial.ContentIdeal

/-! The local Gauss identity for primitive normalized orbits. -/
noncomputable section
open Polynomial TraceRoots TraceNormalize Real
open scoped Classical
namespace LocalGauss

section
variable {K : Type*} [NormedField K]

theorem linear_norm (z : K) : (X - C z).supNorm = max 1 ‖z‖ := by
  refine le_antisymm ?_ (max_le ?_ ?_)
  · obtain ⟨i,hi⟩ := (X - C z).exists_eq_supNorm
    rw [hi]
    by_cases h : i = 0
    · subst i
      simp
    by_cases h₁ : 1 = i
    · subst i
      simp
    rw [coeff_sub, coeff_X, coeff_C, if_neg h, if_neg h₁, sub_zero, norm_zero]
    exact zero_le_one.trans (le_max_left _ _)
  · exact le_trans (by simp) ((X - C z).le_supNorm 1)
  · exact le_trans (by simp) ((X - C z).le_supNorm 0)

variable [IsUltrametricDist K]

theorem mul_norm (p q : K[X]) : (p * q).supNorm = p.supNorm * q.supNorm := by
  exact gaussNorm_mul (v := NormedField.toAbsoluteValue K)
    IsUltrametricDist.norm_add_le_max one_pos p q

theorem prod_norm (s : Finset K) :
    (∏ z ∈ s, (X - C z)).supNorm = ∏ z ∈ s, max 1 ‖z‖ := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.prod_empty, ← C_1, supNorm_C, norm_one]
  | insert z s hz ih =>
    rw [Finset.prod_insert hz, Finset.prod_insert hz, mul_norm, linear_norm, ih]
end

theorem primitive_norm (K : Type*) [NormedField K] [IsUltrametricDist K] {R : P}
    (hp : R.IsPrimitive) : (R.map (algebraMap ℤ K)).supNorm = 1 := by
  refine le_antisymm ?_ ?_
  · obtain ⟨i,hi⟩ := (R.map (algebraMap ℤ K)).exists_eq_supNorm
    rw [hi, coeff_map]
    exact IsUltrametricDist.norm_intCast_le_one K _
  have hI : (1 : ℤ) ∈ Submodule.span ℤ (R.coeffs : Set ℤ) := by
    change (1 : ℤ) ∈ R.contentIdeal
    rw [(isPrimitive_iff_contentIdeal_eq_top R).mp hp]
    exact Submodule.mem_top
  have h : ‖((1 : ℤ) : K)‖ ≤ (R.map (algebraMap ℤ K)).supNorm := by
    generalize (1 : ℤ) = a at hI ⊢
    induction hI using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨n,_,rfl⟩ := mem_coeffs_iff.mp hx
      have hn := (R.map (algebraMap ℤ K)).le_supNorm n
      rw [coeff_map] at hn
      exact hn
    | zero => simpa using (R.map (algebraMap ℤ K)).supNorm_nonneg
    | add x y _ _ ix iy =>
      rw [Int.cast_add]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ix iy)
    | smul a x _ ix =>
      rw [smul_eq_mul, Int.cast_mul, norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _)
        (IsUltrametricDist.norm_intCast_le_one K a)).trans ix
  simpa using h

theorem gauss (K : Type*) [NormedField K] [CharZero K] [IsUltrametricDist K]
    [IsAlgClosed K] {R : P} (hR : Factor R) :
    log ‖(R.leadingCoeff : K)‖ + ∑ z ∈ (R.aroots K).toFinset, log (max 1 ‖z‖) = 0 := by
  have hpol : R.map (algebraMap ℤ K) =
      C (R.leadingCoeff : K) * ∏ z ∈ (R.aroots K).toFinset, (X - C z) := by
    have hf := (IsAlgClosed.splits (R.map (algebraMap ℤ K))).eq_prod_roots
    rw [leadingCoeff_map_of_injective (FaithfulSMul.algebraMap_injective ℤ K)] at hf
    rw [Finset.prod, Multiset.toFinset_val, Multiset.dedup_eq_self.mpr (LocalDiscr.simple K hR)]
    exact hf
  have h := primitive_norm K (hR.irred.isPrimitive hR.degree.ne')
  rw [hpol, mul_norm, supNorm_C, prod_norm] at h
  have hl : (R.leadingCoeff : K) ≠ 0 := Int.cast_ne_zero.mpr hR.lead.ne'
  have hb (z : K) : 0 < max 1 ‖z‖ := lt_max_of_lt_left one_pos
  rw [← Real.log_prod (fun z _ => (hb z).ne'), ← Real.log_mul (norm_ne_zero_iff.mpr hl)
    (Finset.prod_ne_zero_iff.mpr fun z _ => (hb z).ne'), h, Real.log_one]

#print axioms primitive_norm
#print axioms gauss
end LocalGauss
