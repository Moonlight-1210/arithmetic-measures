import ChebUnit

/-! A primitive Eisenstein family with a prescribed reduction at
all primes dividing M and a real root in the unit interval. -/
noncomputable section
open Polynomial TraceRoots TraceNormalize
namespace LocalLift

def poly (M l n : ℕ) : P :=
  C ((M:ℤ)*((l:ℤ)+1))*X^(n+1) + C (l:ℤ)*X^n - C (l:ℤ)*X - C ((M:ℤ)*l)

variable {M l n : ℕ}

lemma coeff (M l n i : ℕ) :
    (poly M l n).coeff i =
      (if i = n+1 then (M:ℤ)*((l:ℤ)+1) else 0) +
      (if i = n then (l:ℤ) else 0) -
      (if i = 1 then (l:ℤ) else 0) -
      (if i = 0 then (M:ℤ)*l else 0) := by
  simp only [poly,coeff_sub,coeff_add,coeff_C_mul_X_pow,coeff_C_mul_X,coeff_C]

lemma top (M l : ℕ) (hn : 2 ≤ n) :
    (poly M l n).coeff (n+1) = (M:ℤ)*((l:ℤ)+1) := by
  rw [coeff,if_pos rfl,if_neg (by omega),if_neg (by omega),if_neg (by omega)]
  ring

theorem degree (hM : 0 < M) (hn : 2 ≤ n) :
    (poly M l n).natDegree = n+1 := by
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · apply natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi
    rw [coeff,if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega)]
    norm_num
  rw [top M l hn]
  positivity

theorem lead (hM : 0 < M) (hn : 2 ≤ n) :
    (poly M l n).leadingCoeff = (M:ℤ)*((l:ℤ)+1) := by
  rw [leadingCoeff,degree hM hn,top M l hn]

#print axioms LocalLift.degree
#print axioms LocalLift.lead
end LocalLift

