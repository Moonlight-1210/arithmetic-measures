import LocalResidue
import Mathlib.FieldTheory.Finite.Extension
import Mathlib.Analysis.Polynomial.Norm

/-!
Reduction of a local polynomial of degree at most D. Divide by a
coefficient of maximal norm before reducing, so the reduction is
nonzero even when the original polynomial is nonmonic.
-/
noncomputable section
open Polynomial IsLocalRing LocalPadic
open scoped Classical
namespace LocalResidueDegree

variable {p : ℕ} [Fact p.Prime] {n D : ℕ}

lemma mem (z : ℂ_[p]) : z ∈ 𝓞_ℂ_[p] ↔ ‖z‖ ≤ 1 := by
  rw [PadicComplex.norm_eq_norm,PadicComplexInt,Valuation.mem_valuationSubring_iff]
  exact Valued.toNormedField.norm_le_one_iff.symm

lemma residue_zero (x : 𝓞_ℂ_[p]) : residue _ x = 0 ↔ ‖(x:ℂ_[p])‖ < 1 := by
  rw [residue_eq_zero_iff,PadicComplex.norm_eq_norm]
  exact (Valuation.mem_maximalIdeal_iff _ (PadicComplex.valued p).v).trans
    Valued.toNormedField.norm_lt_one_iff.symm

def inc (p : ℕ) [Fact p.Prime] : ℤ_[p] →+* 𝓞_ℂ_[p] :=
  ((algebraMap ℚ_[p] ℂ_[p]).comp (algebraMap ℤ_[p] ℚ_[p])).codRestrict (𝓞_ℂ_[p])
    fun x => (mem _).mpr ((LocalResidue.norm_map (x:ℚ_[p])).trans_le x.property)

lemma residue_map (p : ℕ) [Fact p.Prime] :
    ∃ f : ZMod p →+* ResidueField (𝓞_ℂ_[p]),
      f.comp PadicInt.toZMod = (residue _).comp (inc p) := by
  have hk : RingHom.ker (PadicInt.toZMod (p:=p)) ≤
      RingHom.ker ((residue _).comp (inc p)) := by
    intro x hx
    rw [PadicInt.ker_toZMod,PadicInt.maximalIdeal_eq_span_p,Ideal.mem_span_singleton,
      ← PadicInt.norm_lt_one_iff_dvd,PadicInt.norm_def] at hx
    rw [RingHom.mem_ker,RingHom.comp_apply,residue_zero]
    exact (LocalResidue.norm_map (x:ℚ_[p])).trans_lt hx
  exact ⟨_,RingHom.liftOfSurjective_comp PadicInt.toZMod
    (ZMod.ringHom_surjective _) ⟨_,hk⟩⟩

theorem normalized {Q : Polynomial ℚ_[p]} (hQ : Q ≠ 0) {z : ℂ_[p]} (he : aeval z Q = 0) :
    ∃ P : Polynomial ℤ_[p], P.natDegree ≤ Q.natDegree ∧ P.map PadicInt.toZMod ≠ 0 ∧
      aeval z (P.map (algebraMap ℤ_[p] ℚ_[p])) = 0 := by
  obtain ⟨i,hi⟩ := Q.exists_eq_supNorm
  have hn : ‖Q.coeff i‖ ≠ 0 := by rwa [← hi,Ne,Q.supNorm_eq_zero_iff]
  have hp : 0 < ‖Q.coeff i‖ := (norm_nonneg _).lt_of_ne hn.symm
  let U := C (Q.coeff i)⁻¹ * Q
  have hu : U ∈ Polynomial.lifts (algebraMap ℤ_[p] ℚ_[p]) := by
    rw [lifts_iff_coeff_lifts]
    intro j
    have hj : ‖U.coeff j‖ ≤ 1 := by
      unfold U
      rw [coeff_C_mul,norm_mul,norm_inv,inv_mul_le_iff₀ hp,mul_one]
      exact (Q.le_supNorm j).trans_eq hi
    exact ⟨⟨_,hj⟩,rfl⟩
  obtain ⟨P,hP⟩ := (Polynomial.mem_lifts U).mp hu
  refine ⟨P,?_,?_,?_⟩
  · have hinj : Function.Injective (algebraMap ℤ_[p] ℚ_[p]) := fun _ _ h => PadicInt.ext h
    rw [← natDegree_map_eq_of_injective hinj P,hP]
    exact natDegree_C_mul_le _ _
  · have h₁ : P.coeff i = 1 := by
      apply PadicInt.ext
      change algebraMap ℤ_[p] ℚ_[p] (P.coeff i) = (1:ℚ_[p])
      rw [← coeff_map,hP]
      unfold U
      rw [coeff_C_mul,inv_mul_cancel₀ (norm_ne_zero_iff.mp hn)]
    intro h
    have hh := congrArg (fun V : Polynomial (ZMod p) => V.coeff i) h
    simp only [coeff_map,h₁,map_one,coeff_zero] at hh
    exact one_ne_zero hh
  rw [hP]
  unfold U
  rw [map_mul,he,mul_zero]

lemma finite_field {L : Type*} [Field L] [Algebra (ZMod p) L]
    (hn : 2 ≤ n) (hd : ∀ i : ℕ, 1 ≤ i → i ≤ D → p^i-1 ∣ n-1)
    {x : L} {Q : Polynomial (ZMod p)} (hQ : Q ≠ 0) (hdeg : Q.natDegree ≤ D)
    (he : aeval x Q = 0) : x^n = x := by
  have ha : IsAlgebraic (ZMod p) x := ⟨Q,hQ,he⟩
  have hi := minpoly.irreducible ha.isIntegral
  have hl := (natDegree_le_of_dvd (minpoly.dvd _ x he) hQ).trans hdeg
  let d := (minpoly (ZMod p) x).natDegree
  have hdv := hi.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X.mp (dvd_refl d)
  rw [Nat.card_zmod] at hdv
  obtain ⟨V,hV⟩ := hdv
  have hu : x^(p^d) = x := by
    have ht := congrArg (aeval x) hV
    rw [map_sub,map_pow,aeval_X,map_mul,minpoly.aeval,zero_mul,sub_eq_zero] at ht
    exact ht
  by_cases h : x = 0
  · rw [h,zero_pow (by omega : n ≠ 0)]
  have hpos : 0 < p := (Fact.out (p:=p.Prime) : p.Prime).pos
  have h₁ : x^(p^d-1) = 1 := by
    apply mul_right_cancel₀ h
    rw [← pow_succ,Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr
      (pow_ne_zero d hpos.ne')),hu,one_mul]
  obtain ⟨k,hk⟩ := hd d hi.natDegree_pos hl
  have hkn : n = (p^d-1)*k+1 := by omega
  rw [hkn,pow_succ,pow_mul,h₁,one_pow,one_mul]

lemma reduction {P : Polynomial ℤ_[p]} {x : 𝓞_ℂ_[p]}
    (hP : P.map PadicInt.toZMod ≠ 0) (hdeg : P.natDegree ≤ D)
    (he : aeval (x:ℂ_[p]) (P.map (algebraMap ℤ_[p] ℚ_[p])) = 0)
    (hn : 2 ≤ n) (hd : ∀ i : ℕ, 1 ≤ i → i ≤ D → p^i-1 ∣ n-1) :
    (residue _ x)^n = residue _ x := by
  have ho : eval x (P.map (inc p)) = 0 := by
    apply Subtype.ext
    change (𝓞_ℂ_[p]).subtype (eval x (P.map (inc p))) = 0
    rw [← eval₂_at_apply,eval₂_eq_eval_map,map_map]
    rw [← eval_map_algebraMap,map_map] at he
    exact he
  obtain ⟨f,hf⟩ := residue_map p
  let _ : Algebra (ZMod p) (ResidueField (𝓞_ℂ_[p])) := f.toAlgebra
  apply finite_field hn hd hP (natDegree_map_le.trans hdeg)
  rw [← eval_map_algebraMap]
  change eval (residue _ x) ((P.map PadicInt.toZMod).map f) = 0
  rw [map_map,hf,← map_map,eval_map,eval₂_at_apply,ho,map_zero]

/-- The bound only requires an annihilating polynomial and integrality
of the point. It includes all units as well as the open unit ball. -/
theorem small_le (p : Nat.Primes) {D n : ℕ} (hn : 2 ≤ n)
    (hd : ∀ i : ℕ, 1 ≤ i → i ≤ D → p.val^i-1 ∣ n-1)
    {z : K p} (hz : ‖z‖ ≤ 1)
    (hq : ∃ Q : Polynomial ℚ_[p.val], Q ≠ 0 ∧ Q.natDegree ≤ D ∧ aeval z Q = 0) :
    ‖z^n-z‖ < 1 := by
  obtain ⟨Q,hQ,hdeg,he⟩ := hq
  obtain ⟨P,hle,hP,hx⟩ := normalized hQ he
  let x : 𝓞_ℂ_[p.val] := ⟨z,(mem z).mpr hz⟩
  have hh := reduction (x:=x) hP (hle.trans hdeg) hx hn hd
  apply (residue_zero (x^n-x)).mp
  rw [map_sub,map_pow,hh,sub_self]

theorem small (p : Nat.Primes) {D n : ℕ} (hn : 2 ≤ n)
    (hd : ∀ i : ℕ, 1 ≤ i → i ≤ D → p.val^i-1 ∣ n-1)
    {z : K p} (hz : ‖z‖ = 1)
    (hq : ∃ Q : Polynomial ℚ_[p.val], Q ≠ 0 ∧ Q.natDegree ≤ D ∧ aeval z Q = 0) :
    ‖z^n-z‖ < 1 :=
  small_le p hn hd hz.le hq

#print axioms LocalResidueDegree.small_le
#print axioms LocalResidueDegree.small

#print axioms LocalResidueDegree.normalized
#print axioms LocalResidueDegree.finite_field
end LocalResidueDegree

