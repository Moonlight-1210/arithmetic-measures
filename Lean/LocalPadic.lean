import Mathlib.NumberTheory.Padics.Complex
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
The concrete completed algebraic closures of the p-adic fields.
The logarithmic contributions of a nonzero integer at the finite
places are nonnegative, finitely supported and sum to log |n|.
-/
noncomputable section
open Real Finset
namespace LocalPadic

scoped instance primeFact (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

/-- The complete algebraically closed field at the prime p. -/
abbrev K (p : Nat.Primes) := ℂ_[p.val]

example (p : Nat.Primes) : NormedField (K p) := inferInstance
example (p : Nat.Primes) : CharZero (K p) := inferInstance
example (p : Nat.Primes) : IsAlgClosed (K p) := inferInstance
example (p : Nat.Primes) : IsUltrametricDist (K p) := inferInstance
example (p : Nat.Primes) : CompleteSpace (K p) := inferInstance

section
variable (p : ℕ) [hp : Fact p.Prime]

lemma norm_int (n : ℤ) : ‖(n:ℂ_[p])‖ = ‖(n:ℚ_[p])‖ := by
  have he := PadicComplex.norm_extends' p (n:ℚ_[p])
  rwa [PadicComplex.coe_eq,map_intCast,map_intCast] at he

lemma norm_le (n : ℤ) : ‖(n:ℂ_[p])‖ ≤ 1 := by
  rw [norm_int]
  exact Padic.norm_int_le_one n

lemma nonneg (n : ℤ) : 0 ≤ -log ‖(n:ℂ_[p])‖ :=
  neg_nonneg.mpr (log_nonpos (norm_nonneg _) (norm_le p n))

lemma norm_prime : ‖(p:ℂ_[p])‖ = (p:ℝ)⁻¹ := by
  simpa using norm_int p (p:ℤ)

theorem formula (n : ℤ) (hn : n ≠ 0) :
    -log ‖(n:ℂ_[p])‖ = (n.natAbs.factorization p : ℝ) * log p := by
  have hq : (n:ℚ) ≠ 0 := by exact_mod_cast hn
  rw [norm_int,show (n:ℚ_[p]) = ((n:ℚ):ℚ_[p]) by norm_cast,
    Padic.eq_padicNorm,padicNorm.eq_zpow_of_nonzero hq,padicValRat.of_int,
    zpow_neg,zpow_natCast,Nat.factorization_def n.natAbs hp.out,padicValInt]
  push_cast
  rw [log_inv,neg_neg,log_pow]

end

theorem product_formula (n : ℤ) (hn : n ≠ 0) :
    HasSum (fun p : Nat.Primes => -log ‖(n:K p)‖) (log |(n:ℝ)|) := by
  have ha := Int.natAbs_ne_zero.mpr hn
  let S : Finset Nat.Primes := n.natAbs.primeFactors.subtype Nat.Prime
  have hz (p : Nat.Primes) (hp : p ∉ S) : -log ‖(n:K p)‖ = 0 := by
    have hd : ¬p.val ∣ n.natAbs :=
      fun h => hp (mem_subtype.mpr (Nat.mem_primeFactors.mpr ⟨p.property,h,ha⟩))
    rw [formula p.val n hn,Nat.factorization_eq_zero_of_not_dvd hd,Nat.cast_zero,zero_mul]
  have he : ∑ p ∈ S, -log ‖(n:K p)‖ = log |(n:ℝ)| := by
    have hu : (∏ p ∈ n.natAbs.primeFactors, (p:ℝ)^n.natAbs.factorization p) = |(n:ℝ)| := by
      have ht := congrArg (Nat.cast : ℕ → ℝ) (Nat.prod_primeFactors_pow_factorization ha).symm
      push_cast at ht
      exact ht.trans (by simp)
    have hp (p : ℕ) (h : p ∈ n.natAbs.primeFactors) : p.Prime :=
      (Nat.mem_primeFactors.mp h).1
    have hne (p : ℕ) (h : p ∈ n.natAbs.primeFactors) :
        (p:ℝ)^n.natAbs.factorization p ≠ 0 :=
      pow_ne_zero _ (by exact_mod_cast (hp p h).ne_zero)
    rw [← hu,log_prod hne,← sum_subtype_of_mem
      (fun p : ℕ => log ((p:ℝ)^n.natAbs.factorization p)) hp]
    exact sum_congr rfl fun p _ => (formula p.val n hn).trans (log_pow _ _).symm
  rw [← he]
  exact hasSum_sum_of_ne_finset_zero hz

theorem sum_bound (S : Finset Nat.Primes) (n : ℤ) (hn : n ≠ 0) :
    ∑ p ∈ S, -log ‖(n:K p)‖ ≤ log |(n:ℝ)| := by
  have ht := product_formula n hn
  rw [← ht.tsum_eq]
  exact ht.summable.sum_le_tsum S fun p _ => nonneg p.val n

theorem bound (p : ℕ) [hp : Fact p.Prime] (n : ℤ) (hn : n ≠ 0) :
    -log ‖(n:ℂ_[p])‖ ≤ log |(n:ℝ)| := by
  have ht := product_formula n hn
  rw [← ht.tsum_eq]
  exact ht.summable.le_tsum ⟨p,hp.out⟩ fun q _ => nonneg q.val n

#print axioms PadicComplex.normedField
#print axioms PadicComplex.charZero
#print axioms PadicComplex.isAlgClosed
#print axioms PadicComplex.isUltrametricDist
#print axioms LocalPadic.formula
#print axioms LocalPadic.product_formula
#print axioms LocalPadic.sum_bound
#print axioms LocalPadic.bound
end LocalPadic

