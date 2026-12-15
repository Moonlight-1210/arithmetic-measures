import CubicRoots
import Mathlib.RingTheory.Polynomial.Resultant.Basic

/-! Conjugation symmetry, the classification in degrees one and two,
and the discriminant of the cubic example. -/
noncomputable section
open Polynomial TraceRoots TraceNormalize
open scoped Classical ComplexConjugate
namespace CubicSplit

variable {p : P} {z : ℂ}

theorem conjugate (hz : z ∈ rootsOf p) : conj z ∈ rootsOf p := by
  rw [rootsOf,Multiset.mem_toFinset,mem_aroots] at hz ⊢
  let ψ : ℂ →ₐ[ℤ] ℂ := { starRingEnd ℂ with commutes' := fun i => by simp }
  refine ⟨hz.1,?_⟩
  change aeval (ψ z) p = 0
  rw [aeval_algHom_apply,hz.2,map_zero]

lemma pair (hp : Factor p) (hd : p.natDegree ≤ 2) (hz : z ∈ rootsOf p)
    (h : 0 < z.im) : p.natDegree = 2 ∧ rootsOf p = {z,conj z} := by
  have hn : z ≠ conj z := by
    intro he
    have hi := congrArg Complex.im he
    rw [Complex.conj_im] at hi
    linarith
  have hs : ({z,conj z} : Finset ℂ) ⊆ rootsOf p := by
    intro w hw
    rw [Finset.mem_insert,Finset.mem_singleton] at hw
    rcases hw with rfl|rfl
    · exact hz
    exact conjugate hz
  have hc : ({z,conj z} : Finset ℂ).card = 2 := by simp [hn]
  have hr := count_roots hp.simple
  have hle := Finset.card_le_card hs
  rw [hc,hr] at hle
  exact ⟨le_antisymm hd hle,(Finset.eq_of_subset_of_card_le hs (by rwa [hc,hr])).symm⟩

theorem cases (hp : Factor p) (hd : p.natDegree ≤ 2) :
    (∀ z ∈ rootsOf p, z.im = 0) ∨
    (p.natDegree = 2 ∧ ∃ z, rootsOf p = {z,conj z} ∧ 0 < z.im) := by
  by_cases h : ∀ z ∈ rootsOf p, z.im = 0
  · exact Or.inl h
  push Not at h
  obtain ⟨z,hz,hz'⟩ := h
  right
  obtain ⟨w,hw,hw'⟩ : ∃ w ∈ rootsOf p, 0 < w.im := by
    rcases lt_or_gt_of_ne hz' with hneg|hpos
    · exact ⟨conj z,conjugate hz,by rw [Complex.conj_im]; linarith⟩
    exact ⟨z,hz,hpos⟩
  obtain ⟨he,hr⟩ := pair hp hd hw hw'
  exact ⟨he,w,hr,hw'⟩

theorem discr : CubicRoots.p.discr = -23 := by
  have hd : CubicRoots.p.degree = 3 := by
    rw [degree_eq_natDegree CubicRoots.irred.ne_zero,CubicRoots.degree]
    rfl
  rw [discr_of_degree_eq_three hd]
  norm_num [CubicRoots.p,coeff_add,coeff_sub,coeff_C_mul_X_pow,coeff_C_mul_X,coeff_C,coeff_X]

#print axioms conjugate
#print axioms cases
#print axioms discr
end CubicSplit

