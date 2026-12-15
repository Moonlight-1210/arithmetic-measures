import ChebLimit
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Tactic.NormNum.IsSquare
import Mathlib.Tactic.ComputeDegree

/-! The normalized quadratic with roots (5 ± √5)/10 in the unit interval. -/
noncomputable section
open Polynomial TraceRoots TraceNormalize
namespace LocalFive

def q : P := C 5 * X^2 - C 5 * X + 1

theorem degree : q.natDegree = 2 := by
  unfold q
  compute_degree!

theorem lead : q.leadingCoeff = 5 := by
  rw [leadingCoeff, degree]
  unfold q
  compute_degree!

theorem irred : Irreducible q := by
  have hp : q.IsPrimitive := by
    rw [isPrimitive_iff_isUnit_of_C_dvd]
    intro c hc
    apply isUnit_of_dvd_one
    have hh := (map_dvd (evalRingHom (0 : ℤ)) hc)
    simpa [q] using hh
  apply (IsPrimitive.Int.irreducible_iff_irreducible_map_cast hp).mpr
  apply irreducible_of_degree_le_three_of_not_isRoot
  · rw [natDegree_map_eq_of_injective (Int.cast_injective (α := ℚ)), degree]
    decide
  intro x hx
  norm_num [IsRoot.def, q] at hx
  have hns : ¬ IsSquare (5 : ℚ) := by norm_num
  exact hns ⟨10*x-5, by linarith⟩

theorem factor : Factor q := ⟨irred, by rw [degree]; decide, by rw [lead]; decide⟩

theorem inside : ChebUnit.InUnit q := by
  intro z hz
  have h := (mem_aroots.mp hz).2
  simp only [q, map_add, map_sub, map_mul, map_pow, aeval_C, aeval_X, map_one] at h
  norm_num at h
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  norm_num [pow_two] at hre him
  have hi : z.im = 0 := by
    have ht : (2*z.re - 1)*z.im = 0 := by linarith
    rcases mul_eq_zero.mp ht with he|he
    · have hhalf : z.re = 1/2 := by linarith
      rw [hhalf] at hre
      nlinarith [sq_nonneg z.im]
    exact he
  rw [hi] at hre
  refine ⟨Complex.ext rfl (by simpa using hi), ?_, ?_⟩ <;> nlinarith [sq_nonneg (z.re-1)]

#print axioms degree
#print axioms lead
#print axioms factor
#print axioms inside
end LocalFive
