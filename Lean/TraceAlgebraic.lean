import TraceNormalizeValue
import Mathlib.Data.EReal.Basic

/-!
The elementary direction in the trace comparison.

The cofinite limit inferior is taken over actual algebraic integers in
the complex plane. Conjugates are the roots with multiplicity of the monic
minimal polynomial over the integers. We work in the extended reals so
that no boundedness or infinitude premise is hidden in the definition.

The converse existence of infinitely many small traces above the finite
dual value is isolated at the end. It is not an input to the lower bound.
-/
noncomputable section
open Polynomial Filter TraceRoots TraceExceptions TraceArcsine TraceNormalize
open scoped Classical
namespace TraceAlgebraic

/-- Nonnegative real conjugates, including zero as in Example 5.9. -/
def integers : Set ℂ :=
  {z | IsIntegral ℤ z ∧ ∀ w ∈ (minpoly ℤ z).aroots ℂ, w = (w.re : ℂ) ∧ 0 ≤ w.re}

/-- The sum of the conjugates divided by the degree. -/
def normalized (z : integers) : ℝ :=
  (((minpoly ℤ z.val).aroots ℂ).map Complex.re).sum / (minpoly ℤ z.val).natDegree

def traceLimit : EReal := Filter.liminf (fun z : integers => (normalized z : EReal)) cofinite

def smallNumbers (t : ℝ) : Set integers := {z | normalized z < t}

def smallPolynomials (t : ℝ) : Set P := {p | Target p ∧ mean p < t}

variable {t : ℝ} {p : P}

lemma target (z : integers) : Target (minpoly ℤ z.val) :=
  ⟨minpoly.monic z.property.1,minpoly.irreducible z.property.1,
    minpoly.natDegree_pos z.property.1,z.property.2⟩

lemma normalized_eq (z : integers) : normalized z = mean (minpoly ℤ z.val) := rfl

lemma is_conjugate (z : integers) : z.val ∈ rootsOf (minpoly ℤ z.val) := by
  rw [rootsOf,Multiset.mem_toFinset]
  exact mem_aroots.mpr ⟨minpoly.ne_zero z.property.1,minpoly.aeval ℤ z.val⟩

lemma of_conjugate (hp : Target p) {z : ℂ} (hz : z ∈ rootsOf p) :
    z ∈ integers ∧ minpoly ℤ z = p := by
  have hz' : z ∈ p.aroots ℂ := by simpa [rootsOf] using hz
  have he := (mem_aroots.mp hz').2
  have hi : IsIntegral ℤ z := ⟨p,hp.monic,he⟩
  have hm : minpoly ℤ z = p := eq_of_monic_of_associated (minpoly.monic hi) hp.monic
    ((minpoly.irreducible hi).associated_of_dvd hp.irred
      (minpoly.isIntegrallyClosed_dvd hi he))
  exact ⟨⟨hi,by rw [hm]; exact hp.real⟩,hm⟩

lemma realize (hp : Target p) : ∃ z : integers, minpoly ℤ z.val = p := by
  have hh : 0 < (rootsOf p).card := by
    rw [count_roots (Factor.target hp).simple]
    exact hp.pos
  obtain ⟨z,hz⟩ := Finset.card_pos.mp hh
  obtain ⟨hi,he⟩ := of_conjugate hp hz
  exact ⟨⟨z,hi⟩,he⟩

theorem minpoly_image (t : ℝ) :
    (fun z : integers => minpoly ℤ z.val) '' smallNumbers t = smallPolynomials t := by
  ext p
  constructor
  · rintro ⟨z,hz,rfl⟩
    exact ⟨target z,hz⟩
  rintro ⟨hp,ht⟩
  obtain ⟨z,rfl⟩ := realize hp
  exact ⟨z,ht,rfl⟩

theorem finite_iff (t : ℝ) : (smallNumbers t).Finite ↔ (smallPolynomials t).Finite := by
  constructor
  · intro h
    rw [← minpoly_image]
    exact h.image _
  intro h
  have hu := h.biUnion (t:=fun p => (↑(rootsOf p) : Set ℂ))
    (fun p _ => (rootsOf p).finite_toSet)
  apply (hu.preimage (f:=fun z : integers => z.val) Subtype.val_injective.injOn).subset
  intro z hz
  exact Set.mem_iUnion.mpr ⟨minpoly ℤ z.val,
    Set.mem_iUnion.mpr ⟨show minpoly ℤ z.val ∈ smallPolynomials t from ⟨target z,hz⟩,
      is_conjugate z⟩⟩

theorem finite_polynomials (ht : t < dualValue) : (smallPolynomials t).Finite := by
  let H := max dualValue (4*TraceSupport.C)+1
  have hH : dualValue < H := lt_add_of_le_of_pos (le_max_left _ _) zero_lt_one
  have hc : 4*TraceSupport.C ≤ H :=
    (lt_add_of_le_of_pos (le_max_right _ _) zero_lt_one).le
  obtain ⟨A,a,b,hb,ho,hs⟩ :=
    dual_sup.approximates ((3*dualValue+t)/4) (by linarith)
  apply A.finite_toSet.subset
  rintro p ⟨hp,he⟩
  exact (TraceSupport.forced_coefficient hH hc hp (he.trans ht) ho hs (by linarith)).1

theorem finite_numbers (ht : t < dualValue) : (smallNumbers t).Finite :=
  (finite_iff t).mpr (finite_polynomials ht)

/-- Unconditional lower bound for the algebraic trace limit. -/
theorem dual_le_trace : (dualValue:EReal) ≤ traceLimit := by
  rw [traceLimit,Filter.le_liminf_iff]
  intro y hy
  obtain ⟨t,h₁,h₂⟩ := EReal.exists_between_coe_real hy
  have he : ∀ᶠ z : integers in cofinite, t ≤ normalized z := by
    rw [eventually_cofinite]
    simpa only [smallNumbers,not_le] using finite_numbers (EReal.coe_lt_coe_iff.mp h₂)
  exact he.mono fun z hz => h₁.trans_le (EReal.coe_le_coe_iff.mpr hz)

/-- The arithmetic approximation direction left to prove externally. -/
def Approximation : Prop := ∀ t : ℝ, dualValue < t → (smallNumbers t).Infinite

theorem approximation_iff_polynomials :
    Approximation ↔ ∀ t : ℝ, dualValue < t → (smallPolynomials t).Infinite := by
  simp only [Approximation,Set.Infinite,finite_iff]

theorem equality_iff_approximation : traceLimit = (dualValue:EReal) ↔ Approximation := by
  constructor
  · intro he t ht
    have hl := he.le
    rw [traceLimit,Filter.liminf_le_iff] at hl
    have hf := hl t (EReal.coe_lt_coe_iff.mpr ht)
    simpa only [Filter.Frequently,eventually_cofinite,smallNumbers,Set.Infinite,
      not_not,EReal.coe_lt_coe_iff] using hf
  intro h
  refine le_antisymm ?_ dual_le_trace
  rw [traceLimit,Filter.liminf_le_iff]
  intro y hy
  obtain ⟨t,h₁,h₂⟩ := EReal.exists_between_coe_real hy
  have hf : ∃ᶠ z : integers in cofinite, normalized z < t := by
    simpa only [Filter.Frequently,eventually_cofinite,smallNumbers,Set.Infinite,not_not] using
      h t (EReal.coe_lt_coe_iff.mp h₁)
  exact hf.mono fun z hz => (EReal.coe_lt_coe_iff.mpr hz).trans h₂

#print axioms finite_iff
#print axioms finite_numbers
#print axioms dual_le_trace
#print axioms equality_iff_approximation
end TraceAlgebraic
end
