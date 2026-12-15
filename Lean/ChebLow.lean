import ChebExceptional

/-!
Unweighted exceptional factors. The strict cubic bound covers every
normalized integer factor in the interval whose leading coefficient
is at most two to the power of its degree.
-/
noncomputable section
open Real Polynomial TraceRoots TraceNormalize ChebUnit ChebStability ChebExceptional
namespace ChebLow

theorem of_lead {R : P} (hR : Factor R) (hi : InUnit R)
    (hl : (R.leadingCoeff : ℝ) ≤ 2^R.natDegree) : Low (fun _ => 0) R := by
  refine ⟨hR,hi,?_⟩
  rw [deficit,value_zero,sub_pos]
  apply lt_of_le_of_lt _ ChebValue.unit_strict
  have hp : (0 : ℝ) < R.natDegree := Nat.cast_pos.mpr hR.degree
  have ha : (0 : ℝ) < R.leadingCoeff := Int.cast_pos.mpr hR.lead
  have hb := log_le_log ha hl
  rw [log_pow,mul_comm] at hb
  simp [orbitValue,field]
  rw [div_le_iff₀ hp,logLead,← Complex.ofReal_intCast,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos ha]
  exact hb

theorem zero : Low (fun _ => 0) X := by
  refine of_lead ⟨?_,by simp,by simp⟩ ?_ (by norm_num)
  · simpa using irreducible_X_sub_C (0 : ℤ)
  intro z hz
  have he := (mem_aroots.mp hz).2
  rw [aeval_X] at he
  simp [he,I]

theorem one : Low (fun _ => 0) (X-1) := by
  have hd : (X-1 : P).natDegree = 1 := by simpa using natDegree_X_sub_C (1 : ℤ)
  have hl : (X-1 : P).leadingCoeff = 1 := by simpa using leadingCoeff_X_sub_C (1 : ℤ)
  refine of_lead ⟨?_,by rw [hd]; decide,by rw [hl]; norm_num⟩ ?_ (by rw [hl,hd]; norm_num)
  · simpa using irreducible_X_sub_C (1 : ℤ)
  intro z hz
  have he := (mem_aroots.mp hz).2
  rw [map_sub,aeval_X,map_one,sub_eq_zero] at he
  simp [he,I]

theorem half : Low (fun _ => 0) (C 2*X-1) := by
  have hd : (C (2:ℤ)*X-1).natDegree = 1 := by
    rw [natDegree_sub_eq_left_of_natDegree_lt
      (by rw [natDegree_C_mul (by norm_num)]; simp),natDegree_C_mul (by norm_num),natDegree_X]
  have hl : (C (2:ℤ)*X-1).leadingCoeff = 2 := by
    rw [leadingCoeff_sub_of_degree_lt (by rw [degree_C_mul_X (by norm_num)]; simp),
      leadingCoeff_C_mul_X]
  refine of_lead ⟨?_,by rw [hd]; decide,by rw [hl]; norm_num⟩ ?_ (by rw [hl,hd]; norm_num)
  · have hc : IsRelPrime (2:ℤ) (-1) := isUnit_one.neg.isRelPrime_right
    simpa [sub_eq_add_neg] using irreducible_C_mul_X_add_C (by norm_num) hc
  intro z hz
  have he := (mem_aroots.mp hz).2
  rw [map_sub,map_mul,aeval_C,aeval_X,map_one,sub_eq_zero] at he
  norm_num at he
  have he' : z = 1/2 := (eq_div_iff (by norm_num : (2:ℂ) ≠ 0)).mpr ((mul_comm _ _).trans he)
  norm_num [he',I]

#print axioms of_lead
#print axioms ChebLow.zero
#print axioms ChebLow.one
#print axioms half
end ChebLow
