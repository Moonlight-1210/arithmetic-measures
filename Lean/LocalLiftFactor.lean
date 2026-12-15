import LocalLift
import Mathlib.RingTheory.Polynomial.Eisenstein.Criterion
import Mathlib.Data.Nat.Prime.Int

/-! Irreducibility and a distinguished real conjugate of the lift. -/
noncomputable section
open Polynomial TraceRoots TraceNormalize
namespace LocalLift

variable {M l n : ℕ}

lemma coprime (hl : l.Prime) (hnd : ¬ l ∣ M) : IsCoprime (l:ℤ) ((M:ℤ)*((l:ℤ)+1)) := by
  have hp := Nat.prime_iff_prime_int.mp hl
  rw [hp.coprime_iff_not_dvd,hp.dvd_mul,Int.natCast_dvd_natCast,dvd_add_self_left]
  exact not_or.mpr ⟨hnd,fun h => hp.not_isUnit (isUnit_of_dvd_one h)⟩

lemma primitive (hl : l.Prime) (hnd : ¬ l ∣ M) (hn : 2 ≤ n) :
    (poly M l n).IsPrimitive := by
  apply isPrimitive_iff_isUnit_of_C_dvd.mpr
  intro r hr
  have h := (C_dvd_iff_dvd_coeff _ _).mp hr
  have h₁ := h n
  rw [coeff,if_neg (by omega),if_pos rfl,if_neg (by omega),if_neg (by omega),
    zero_add,sub_zero,sub_zero] at h₁
  exact (coprime hl hnd).isUnit_of_dvd' h₁ (by rw [← top M l hn]; exact h _)

theorem factor (hM : 0 < M) (hl : l.Prime) (hnd : ¬ l ∣ M) (hn : 2 ≤ n) :
    Factor (poly M l n) := by
  have hp := Nat.prime_iff_prime_int.mp hl
  have hd : 0 < (poly M l n).natDegree := by rw [degree hM hn]; omega
  refine ⟨?_,hd,by rw [lead hM hn]; positivity⟩
  apply irreducible_of_eisenstein_criterion
    ((Ideal.span_singleton_prime hp.ne_zero).mpr hp) _ _
    (natDegree_pos_iff_degree_pos.mp hd) _ (primitive hl hnd hn)
  · rw [lead hM hn,Ideal.mem_span_singleton]
    exact hp.coprime_iff_not_dvd.mp (coprime hl hnd)
  · intro i hi
    have hi' := coe_lt_degree.mp hi
    rw [degree hM hn] at hi'
    rw [Ideal.mem_span_singleton,coeff,if_neg hi'.ne,zero_add]
    apply dvd_sub
    · apply dvd_sub <;> split <;> simp
    split
    · exact dvd_mul_left _ _
    exact dvd_zero _
  · rw [Ideal.span_singleton_pow,Ideal.mem_span_singleton,coeff,if_neg (by omega),
      if_neg (by omega),if_neg (by omega),if_pos rfl,zero_add,sub_zero,zero_sub,dvd_neg,
      sq,mul_dvd_mul_iff_right hp.ne_zero,Int.natCast_dvd_natCast]
    exact hnd

theorem root (hM : 0 < M) (hl : l.Prime) (hnd : ¬ l ∣ M) (hn : 2 ≤ n) :
    ∃ x : ℝ, x ∈ ChebUnit.I ∧ (x:ℂ) ∈ rootsOf (poly M l n) := by
  let f (x : ℝ) := (M:ℝ)*((l:ℝ)+1)*x^(n+1) + (l:ℝ)*x^n - (l:ℝ)*x - (M:ℝ)*l
  have hc : Continuous f := by unfold f; fun_prop
  have h₀ : f 0 ≤ 0 := by
    simp only [f,zero_pow (by omega : n ≠ 0),zero_pow (by omega : n+1 ≠ 0),mul_zero,
      zero_add,sub_zero,zero_sub]
    exact neg_nonpos.mpr (by positivity)
  have h₁ : 0 ≤ f 1 := by
    have he : f 1 = M := by simp only [f,one_pow]; ring
    rw [he]
    positivity
  obtain ⟨x,hx,he⟩ := intermediate_value_Icc (show (0:ℝ) ≤ 1 by norm_num) hc.continuousOn
    (show (0:ℝ) ∈ Set.Icc (f 0) (f 1) from ⟨h₀,h₁⟩)
  refine ⟨x,hx,Multiset.mem_toFinset.mpr (mem_aroots.mpr
    ⟨(factor hM hl hnd hn).irred.ne_zero,?_⟩)⟩
  simp only [poly,map_sub,map_add,map_mul,map_pow,aeval_X,aeval_C,algebraMap_int_eq,
    Int.coe_castRingHom]
  unfold f at he
  have ht := congrArg Complex.ofReal he
  push_cast at ht ⊢
  exact ht

#print axioms LocalLift.factor
#print axioms LocalLift.root
end LocalLift

