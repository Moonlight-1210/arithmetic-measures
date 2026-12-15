import ChebUnit
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Tactic.ComputeDegree
import Mathlib.Algebra.Field.ZMod

/-! A primitive cubic without roots on the unit interval. All root
bounds are rational and all signs are decided by exact arithmetic. -/
noncomputable section
open Polynomial TraceRoots TraceNormalize
open scoped Classical ComplexConjugate
namespace CubicRoots

def p : P := C 83 * X^3 + C 199 * X^2 - C 274 * X + C 77

theorem degree : p.natDegree = 3 := by
  unfold p
  compute_degree!

theorem lead : p.leadingCoeff = 83 := by
  rw [leadingCoeff,degree]
  unfold p
  compute_degree!

private lemma primitive : p.IsPrimitive := by
  apply isPrimitive_iff_isUnit_of_C_dvd.mpr
  intro c hc
  have h := (C_dvd_iff_dvd_coeff _ _).mp hc
  have h₃ : c ∣ (83:ℤ) := by rw [← lead,leadingCoeff]; exact h _
  have h₀ : c ∣ (77:ℤ) := by simpa [p] using h 0
  apply isUnit_of_dvd_one
  rw [show (1:ℤ) = 13*83 - 14*77 by norm_num]
  exact dvd_sub (dvd_mul_of_dvd_right h₃ _) (dvd_mul_of_dvd_right h₀ _)

private abbrev φ := Int.castRingHom (ZMod 2)

private lemma mapped_lead : φ p.leadingCoeff ≠ 0 := by
  rw [lead]
  decide

private lemma mapped_irred : Irreducible (p.map φ) := by
  apply irreducible_of_degree_le_three_of_not_isRoot
  · rw [natDegree_map_of_leadingCoeff_ne_zero φ mapped_lead, degree]
    decide
  intro x
  rw [IsRoot.def]
  simp only [p,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_C,
    Polynomial.map_sub,Polynomial.map_X,eval_add,eval_mul,eval_pow,eval_C,eval_sub,eval_X]
  exact (by decide : ∀ x : ZMod 2,
    φ 83 * x^3 + φ 199 * x^2 - φ 274 * x + φ 77 ≠ 0) x

private lemma of_mapped_unit (a : P) (ha : a ∣ p) (hu : IsUnit (a.map φ)) : IsUnit a := by
  have hne : φ a.leadingCoeff ≠ 0 := by
    obtain ⟨b,hb⟩ := ha
    have h := mapped_lead
    rw [hb, leadingCoeff_mul, _root_.map_mul] at h
    exact left_ne_zero_of_mul h
  have hd := natDegree_eq_zero_of_isUnit hu
  rw [natDegree_map_of_leadingCoeff_ne_zero φ hne] at hd
  have he := eq_C_of_natDegree_eq_zero hd
  rw [he] at ha ⊢
  exact isUnit_C.mpr ((isPrimitive_iff_isUnit_of_C_dvd.mp primitive) _ ha)

theorem irred : Irreducible p := by
  refine ⟨fun h => mapped_irred.not_isUnit (IsUnit.map (mapRingHom φ) h),?_⟩
  intro a b h
  have hv := mapped_irred.isUnit_or_isUnit ((congrArg (Polynomial.map φ) h).trans
    (Polynomial.map_mul φ))
  exact hv.imp (of_mapped_unit a (Dvd.intro b h.symm))
    (of_mapped_unit b (Dvd.intro_left a h.symm))

theorem factor : Factor p := ⟨irred,by rw [degree]; decide,by rw [lead]; decide⟩

private def f (x : ℝ) : ℝ := 83*x^3 + 199*x^2 - 274*x + 77

private def t (s : ℝ) : ℝ := -(199/83+s)/2

private def b2 (s : ℝ) : ℝ := 3*(t s)^2 + (398*t s - 274)/83

private lemma interval :
    ∃ s : ℝ, f s = 0 ∧ -7/2 < s ∧ s < -17/5 ∧ 1/2 < t s ∧ t s < 3/5 ∧
      0 < b2 s ∧ b2 s < (1/40000)^2 := by
  let a : ℝ := -34367085776/10000000000
  let b : ℝ := -34367085775/10000000000
  have ha : 0 < b2 b := by norm_num [b2,t,b]
  have hb : b2 a < (1/40000)^2 := by norm_num [b2,t,a]
  have hab : a ≤ b := by norm_num [a,b]
  have hc : Continuous f := by unfold f; fun_prop
  obtain ⟨s,⟨hs,hs'⟩,he⟩ := intermediate_value_Icc hab hc.continuousOn
    (show (0:ℝ) ∈ Set.Icc (f a) (f b) by constructor <;> norm_num [a,b,f])
  have h₁ : -7/2 < s := lt_of_lt_of_le (by norm_num [a]) hs
  have h₂ : s < -17/5 := lt_of_le_of_lt hs' (by norm_num [b])
  have hlo : 1/2 < t s := by unfold t; linarith
  have hhi : t s < 3/5 := by unfold t; linarith
  have antitone : Antitone t := by
    intro x y h
    unfold t
    linarith
  have hl := antitone hs'
  have hu := antitone hs
  refine ⟨s,he,h₁,h₂,hlo,hhi,ha.trans_le ?_,lt_of_le_of_lt ?_ hb⟩
  · unfold b2
    exact add_le_add (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (show 0 ≤ t b by norm_num [t,b]) hl 2) (by norm_num))
      (div_le_div_of_nonneg_right
        (sub_le_sub (mul_le_mul_of_nonneg_left hl (by norm_num)) le_rfl) (by norm_num))
  unfold b2
  exact add_le_add (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (show 0 ≤ t s by linarith) hu 2) (by norm_num))
    (div_le_div_of_nonneg_right
      (sub_le_sub (mul_le_mul_of_nonneg_left hu (by norm_num)) le_rfl) (by norm_num))

private lemma split {s b : ℝ} (he : f s = 0) (hb : b^2 = b2 s) (x : ℂ) :
    aeval x p = 83 * (x - (s:ℂ)) * (x - ((t s:ℂ) + b * Complex.I)) *
      (x - conj ((t s:ℂ) + b * Complex.I)) := by
  simp only [p,map_add,map_sub,map_mul,map_pow,aeval_C,aeval_X,algebraMap_int_eq,
    Int.coe_castRingHom,Complex.conj_ofReal,Complex.conj_I]
  push_cast
  have h₁ := congrArg Complex.ofReal he
  have h₂ := congrArg Complex.ofReal hb
  unfold f at h₁
  unfold b2 t at h₂
  unfold t
  push_cast at h₁ h₂ ⊢
  rw [show ∀ a : ℂ, 83 * (x - (s:ℂ)) * (x - (a + b * Complex.I)) *
      (x - (a + b * -Complex.I)) =
      83 * (x - (s:ℂ)) * ((x - a)^2 - (b:ℂ)^2 * Complex.I^2) from fun a => by ring,
    Complex.I_sq,h₂]
  linear_combination h₁

theorem roots : ∃ (s : ℝ) (z : ℂ), rootsOf p = {(s:ℂ), z, conj z} ∧
    -7/2 < s ∧ s < -17/5 ∧ 1/2 < z.re ∧ z.re < 3/5 ∧ 0 < z.im ∧ z.im < 1/40000 := by
  obtain ⟨s,he,hs,hs',ht,ht',hb,hb'⟩ := interval
  let b := Real.sqrt (b2 s)
  have hb2 : b^2 = b2 s := Real.sq_sqrt hb.le
  have hpos : 0 < b := Real.sqrt_pos.mpr hb
  have hl : b < 1/40000 := by nlinarith
  let z : ℂ := (t s:ℂ) + b * Complex.I
  have hz : z.re = t s := by simp [z]
  have hi : z.im = b := by simp [z]
  refine ⟨s,z,?_,hs,hs',hz.symm ▸ ht,hz.symm ▸ ht',hi.symm ▸ hpos,hi.symm ▸ hl⟩
  ext x
  rw [rootsOf,Multiset.mem_toFinset,mem_aroots,split he hb2]
  simp only [mul_eq_zero,sub_eq_zero,Finset.mem_insert,
    Finset.mem_singleton,or_assoc]
  norm_num [z]
  exact fun _ => factor.irred.ne_zero

theorem avoid : ∀ x ∈ ChebUnit.I, aeval (x:ℂ) p ≠ 0 := by
  obtain ⟨s,z,hr,_,hs,_,_,hz,_⟩ := roots
  intro x hx he
  have hmem : (x:ℂ) ∈ rootsOf p :=
    Multiset.mem_toFinset.mpr (mem_aroots.mpr ⟨factor.irred.ne_zero,he⟩)
  rw [hr,Finset.mem_insert,Finset.mem_insert,Finset.mem_singleton] at hmem
  rcases hmem with h|h|h
  · have ha := Complex.ofReal_injective h
    linarith [hx.1]
  · have hi := congrArg Complex.im h
    simp only [Complex.ofReal_im] at hi
    linarith
  have hi := congrArg Complex.im h
  simp only [Complex.ofReal_im,Complex.conj_im] at hi
  linarith

#print axioms roots
#print axioms avoid
#print axioms degree
#print axioms lead
#print axioms factor
end CubicRoots

