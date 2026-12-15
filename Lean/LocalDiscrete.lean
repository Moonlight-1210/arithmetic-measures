import LocalPadic
import Mathlib.FieldTheory.Minpoly.Finite
import Mathlib.Analysis.Normed.Algebra.Basic

/-!
A uniform gap below one in every extension of bounded local degree.
The constant coefficient of the minimal polynomial realizes a power
of the norm in the ground field, where discreteness gives the gap.
-/

noncomputable section
open LocalPadic Polynomial IntermediateField
namespace LocalDiscrete

variable (p : Nat.Primes) {D : ℕ}

section Extension
variable {E : Type*} [NormedField E] [NormedAlgebra ℚ_[p.val] E]
    [FiniteDimensional ℚ_[p.val] E]

theorem exact_power (t : E) :
    ‖t‖ ^ (minpoly ℚ_[p.val] t).natDegree =
    ‖(minpoly ℚ_[p.val] t).coeff 0‖ := by
  have hd : 0 < (minpoly ℚ_[p.val] t).natDegree :=
    minpoly.natDegree_pos (Algebra.IsIntegral.isIntegral t)
  have ht := (NormedAlgebra.norm_eq_spectralNorm ℚ_[p.val] t).trans
    (spectralNorm.spectralNorm_eq_norm_coeff_zero_rpow ℚ_[p.val] E t)
  rw [one_div, Real.eq_rpow_inv (norm_nonneg _) (norm_nonneg _) (by positivity),
    Real.rpow_natCast] at ht
  exact ht

theorem finite (hd : Module.finrank ℚ_[p.val] E ≤ D) {t : E} (hlt : ‖t‖ < 1) :
    ‖t‖ ^ D ≤ 1 / (p.val:ℝ) := by
  have hn := (minpoly.natDegree_le (A:=ℚ_[p.val]) t).trans hd
  have hm : 0 < (minpoly ℚ_[p.val] t).natDegree :=
    minpoly.natDegree_pos (Algebra.IsIntegral.isIntegral t)
  have he := exact_power p t
  have ht := pow_lt_one₀ (norm_nonneg _) hlt hm.ne'
  apply (pow_le_pow_of_le_one (norm_nonneg _) hlt.le hn).trans
  rw [he] at ht ⊢
  have h := Padic.norm_lt_pow_iff_norm_le_pow_sub_one
    ((minpoly ℚ_[p.val] t).coeff 0) 0
  rw [zpow_zero, zero_sub, zpow_neg_one] at h
  rw [one_div]
  exact h.mp ht
end Extension

variable {z : K p} (hq : ∃ Q : Polynomial ℚ_[p.val],
    Q ≠ 0 ∧ Q.natDegree ≤ D ∧ aeval z Q = 0)

include hq

theorem bound {t : K p} (ht : t ∈ IntermediateField.adjoin ℚ_[p.val] ({z} : Set (K p)))
    (hlt : ‖t‖ < 1) : ‖t‖ ^ D ≤ 1 / (p.val:ℝ) := by
  obtain ⟨Q,hQ,hD,hz⟩ := hq
  have ha : IsAlgebraic ℚ_[p.val] z := ⟨Q,hQ,hz⟩
  let E := IntermediateField.adjoin ℚ_[p.val] ({z} : Set (K p))
  let : FiniteDimensional ℚ_[p.val] E := adjoin.finiteDimensional ha.isIntegral
  have hd : Module.finrank ℚ_[p.val] E ≤ D := by
    rw [show Module.finrank ℚ_[p.val] E = _ from adjoin.finrank ha.isIntegral]
    exact (natDegree_le_of_dvd (minpoly.dvd _ _ hz) hQ).trans hD
  exact finite p hd (t:=(⟨t,ht⟩:E)) hlt

theorem root (hlt : ‖z‖ < 1) : ‖z‖ ^ D ≤ 1 / (p.val:ℝ) :=
  bound p hq (mem_adjoin_simple_self _ _) hlt

theorem inverse (hlt : ‖z⁻¹‖ < 1) : ‖z⁻¹‖ ^ D ≤ 1 / (p.val:ℝ) :=
  bound p hq (inv_mem (mem_adjoin_simple_self _ _)) hlt

theorem difference {n : ℕ} (hlt : ‖z^n-z‖ < 1) : ‖z^n-z‖ ^ D ≤ 1 / (p.val:ℝ) := by
  have hz := mem_adjoin_simple_self ℚ_[p.val] z
  exact bound p hq (sub_mem (pow_mem hz n) hz) hlt

#print axioms exact_power
#print axioms finite
#print axioms bound
#print axioms root
#print axioms inverse
#print axioms difference
end LocalDiscrete

