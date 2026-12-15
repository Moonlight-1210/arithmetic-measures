import LocalRoots
import ChebOrbit

/-!
The logarithmic discriminant identity over an arbitrary algebraically
closed normed field of characteristic zero. No archimedean estimate is
used. The diagonal contributes zero by the convention Real.log 0 = 0.
-/
noncomputable section
open Polynomial Real TraceRoots TraceNormalize
open scoped Classical
namespace LocalDiscr

variable (K : Type*) [NormedField K]

lemma multilog (S : Multiset K) (h : 0 ∉ S) :
    log ‖S.prod‖ = (S.map fun z => log ‖z‖).sum := by
  have hp : ‖S.prod‖ = (S.map fun z => ‖z‖).prod := by
    clear h
    induction S using Multiset.induction_on with
    | empty => simp
    | cons z s ih => simp [ih]
  have hn : ∀ t ∈ S.map (fun z => ‖z‖), t ≠ 0 := by
    intro t ht
    obtain ⟨z,hz,rfl⟩ := Multiset.mem_map.mp ht
    exact norm_ne_zero_iff.mpr (fun e => h (e ▸ hz))
  rw [hp,log_multiset_prod hn,Multiset.map_map]
  rfl

variable [CharZero K] {R : P}

lemma sum (hR : Factor R) (f : K → ℝ) :
    ∑ z ∈ (R.aroots K).toFinset, f z = ((R.aroots K).map f).sum := by
  change (((R.aroots K).toFinset.val).map f).sum = _
  rw [Multiset.toFinset_val,Multiset.dedup_eq_self.mpr (simple K hR)]

variable [IsAlgClosed K]

lemma deriv_product (R : P) (z : K) (hz : z ∈ R.aroots K) :
    aeval z (derivative R) = (R.leadingCoeff:K) *
      (((R.aroots K).erase z).map fun w => z-w).prod := by
  let φ := algebraMap ℤ K
  have he : eval z (derivative (R.map φ)) =
      (R.map φ).leadingCoeff * ((((R.map φ).roots).erase z).map fun w => z-w).prod := by
    conv_lhs => rw [(IsAlgClosed.splits (R.map φ)).eq_prod_roots]
    rw [derivative_C_mul,eval_mul,eval_C,eval_multiset_prod_X_sub_C_derivative hz]
  rw [leadingCoeff_map_of_injective (FaithfulSMul.algebraMap_injective ℤ K),
    derivative_map] at he
  unfold φ at he
  rw [eval_map_algebraMap] at he
  exact he

lemma log_deriv (hR : Factor R) (z : K) (hz : z ∈ (R.aroots K).toFinset) :
    aeval z (derivative R) ≠ 0 ∧ log ‖aeval z (derivative R)‖ =
      log ‖(R.leadingCoeff:K)‖ + ∑ w ∈ (R.aroots K).toFinset, log ‖z-w‖ := by
  have hz' := Multiset.mem_toFinset.mp hz
  have hn : 0 ∉ ((R.aroots K).erase z).map (fun w => z-w) := by
    intro h
    obtain ⟨w,hw,he⟩ := Multiset.mem_map.mp h
    exact (simple K hR).notMem_erase ((sub_eq_zero.mp he).symm ▸ hw)
  have hc : (R.leadingCoeff:K) ≠ 0 := Int.cast_ne_zero.mpr hR.lead.ne'
  have he : ((R.aroots K).map fun w => log ‖z-w‖).sum =
      (((R.aroots K).erase z).map fun w => log ‖z-w‖).sum := by
    conv_lhs => rw [← Multiset.cons_erase hz']
    simp
  rw [deriv_product K R z hz',sum K hR,he]
  refine ⟨mul_ne_zero hc (Multiset.prod_ne_zero hn),?_⟩
  rw [norm_mul,log_mul (norm_ne_zero_iff.mpr hc)
    (norm_ne_zero_iff.mpr (Multiset.prod_ne_zero hn)),multilog K _ hn,Multiset.map_map]
  rfl

lemma discr_product (hR : Factor R) :
    (R.discr:K) * (R.leadingCoeff:K) * (-1)^(R.natDegree * (R.natDegree-1)/2) =
      (R.leadingCoeff:K)^(R.natDegree-1) *
        ((R.aroots K).map fun z => aeval z (derivative R)).prod := by
  let φ := algebraMap ℤ K
  have hφ : Function.Injective φ := FaithfulSMul.algebraMap_injective ℤ K
  have hr := resultant_eq_prod_eval (R.map φ) ((derivative R).map φ) (R.natDegree - 1)
    (natDegree_map_le.trans (natDegree_derivative_le R)) (IsAlgClosed.splits _)
  rw [natDegree_map_eq_of_injective hφ,resultant_map_map,leadingCoeff_map_of_injective hφ,
    resultant_deriv (natDegree_pos_iff_degree_pos.mp hR.degree)] at hr
  unfold φ at hr
  simp only [eval_map_algebraMap] at hr
  simp only [map_mul,map_pow,map_neg,map_one] at hr
  exact (by ring : (R.discr:K) * (R.leadingCoeff:K) * (-1)^(R.natDegree * (R.natDegree-1)/2) =
    (-1)^(R.natDegree * (R.natDegree-1)/2) * (R.leadingCoeff:K) * (R.discr:K)).trans hr

theorem log_discr (hR : Factor R) :
    log ‖(R.discr:K)‖ = (2*(R.natDegree:ℝ)-2)*log ‖(R.leadingCoeff:K)‖ +
      ∑ z ∈ (R.aroots K).toFinset, ∑ w ∈ (R.aroots K).toFinset, log ‖z-w‖ := by
  let S := (R.aroots K).map (fun z => aeval z (derivative R))
  have ht := log_deriv K hR
  have hS : 0 ∉ S := by
    intro h
    obtain ⟨z,hz,he⟩ := Multiset.mem_map.mp h
    exact (ht z (Multiset.mem_toFinset.mpr hz)).1 he
  have hc : (R.leadingCoeff:K) ≠ 0 := Int.cast_ne_zero.mpr hR.lead.ne'
  have ha := congrArg norm (discr_product K hR)
  rw [norm_mul,norm_mul,norm_pow,norm_neg,norm_one,one_pow,mul_one,norm_mul,norm_pow] at ha
  have hs := norm_pos_iff.mpr (Multiset.prod_ne_zero hS)
  have hd := norm_pos_iff.mpr hc
  have hδ : 0 < ‖(R.discr:K)‖ := by
    apply pos_of_mul_pos_left _ hd.le
    rw [ha]
    exact mul_pos (pow_pos hd _) hs
  apply_fun log at ha
  have he : log ‖S.prod‖ =
      ∑ z ∈ (R.aroots K).toFinset, log ‖aeval z (derivative R)‖ := by
    rw [multilog K S hS,sum K hR,Multiset.map_map]
    rfl
  rw [log_mul hδ.ne' hd.ne',log_mul (pow_pos hd _).ne' hs.ne',log_pow,he,
    Nat.cast_sub hR.degree,Nat.cast_one] at ha
  have hsum := Finset.sum_congr (s₁:=(R.aroots K).toFinset) rfl fun z hz => (ht z hz).2
  rw [hsum,Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,card K hR] at ha
  linarith

#print axioms LocalDiscr.log_deriv
#print axioms discr_product
#print axioms LocalDiscr.log_discr
end LocalDiscr
