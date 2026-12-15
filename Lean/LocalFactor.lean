import LocalUnramified
import LocalLayers

/-!
Ruling out small local factors at 2. The residue-field conclusion
applies to every embedded extension containing one root, in particular
to any splitting field of the local polynomial.
-/
noncomputable section
open Polynomial TraceNormalize TraceRoots IsLocalRing
open scoped Classical
namespace LocalFactor

abbrev two : Nat.Primes := ⟨2,Nat.prime_two⟩

abbrev Conditions (R : P) : Prop :=
  ∀ z ∈ LocalPlaces.roots R two, ‖z‖ = 1 ∧ ‖z-1‖ = 1 ∧ ‖z^4-z‖ = 1

abbrev poly (R : P) := R.map (algebraMap ℤ ℚ_[2])

variable {R : P}

lemma member (hR : Factor R) {z : ℂ_[2]} (he : aeval z (poly R) = 0) :
    z ∈ LocalPlaces.roots R two := by
  rw [LocalLayers.root_eq,Multiset.mem_toFinset]
  refine mem_aroots.mpr ⟨hR.irred.ne_zero,?_⟩
  rw [poly,aeval_map_algebraMap] at he
  exact he

theorem degree (hR : Factor R) (h : Conditions R) (Q : Polynomial ℚ_[2])
    (hd : 0 < Q.natDegree) (hq : Q ∣ R.map (algebraMap ℤ ℚ_[2])) : 2 < Q.natDegree := by
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_aeval_eq_zero ℂ_[2] Q
    (natDegree_pos_iff_degree_pos.mp hd).ne'
  have he : aeval z (poly R) = 0 := by
    obtain ⟨P,hP⟩ := hq
    rw [poly,hP,map_mul,hz,zero_mul]
  obtain ⟨hu,_,hv⟩ := h z (member hR he)
  exact LocalUnramified.degree hu hv (ne_zero_of_natDegree_gt hd) hz

theorem k_zero (h : Conditions R) : LocalLayers.k R two = 0 := by
  rw [LocalLayers.k,LocalResidue.inside,Finset.card_eq_zero]
  apply Finset.eq_empty_of_forall_notMem
  intro z hz
  obtain ⟨hm,hr⟩ := Finset.mem_filter.mp hz
  obtain ⟨hu,hv,_⟩ := h z hm
  exact LocalUnramified.not_rational hu hv hr

section Extension
variable {E : Type*} [Field E] [Algebra ℚ_[2] E]

/-- The valuation ring of the restriction of the 2-adic absolute value. -/
def integers (σ : E →ₐ[ℚ_[2]] ℂ_[2]) : ValuationSubring E :=
  (𝓞_ℂ_[2]).comap σ.toRingHom

lemma mem_iff (σ : E →ₐ[ℚ_[2]] ℂ_[2]) (x : E) :
    x ∈ integers σ ↔ ‖σ x‖ ≤ 1 := by
  rw [integers,ValuationSubring.mem_comap,PadicComplex.norm_eq_norm 2,PadicComplexInt,
    Valuation.mem_valuationSubring_iff]
  exact Valued.toNormedField.norm_le_one_iff.symm

lemma unit (σ : E →ₐ[ℚ_[2]] ℂ_[2]) (x : integers σ) (hx : ‖σ (x:E)‖ = 1) :
    IsUnit x := by
  have hn : (x:E) ≠ 0 := by
    intro he
    rw [he,map_zero,norm_zero] at hx
    exact zero_ne_one hx
  have hi : (x:E)⁻¹ ∈ integers σ := by
    rw [mem_iff,map_inv₀,norm_inv,hx,inv_one]
  refine isUnit_iff_exists_inv.mpr ⟨⟨_,hi⟩,?_⟩
  exact Subtype.ext (mul_inv_cancel₀ hn)

lemma residue_witness (σ : E →ₐ[ℚ_[2]] ℂ_[2]) {x : E} (hx : ‖σ x‖ = 1)
    (h₄ : ‖(σ x)^4-σ x‖ = 1) :
    ∃ u : ResidueField (integers σ), u^4 ≠ u := by
  let y : integers σ := ⟨x,(mem_iff σ x).mpr hx.le⟩
  refine ⟨residue _ y,?_⟩
  rw [← sub_ne_zero,← map_pow,← map_sub,residue_ne_zero_iff_isUnit]
  apply unit
  change ‖σ (x^4-x)‖ = 1
  rw [map_sub,map_pow,h₄]

theorem residue_of_root (hR : Factor R) (h : Conditions R)
    (σ : E →ₐ[ℚ_[2]] ℂ_[2]) {x : E} (hx : aeval x (poly R) = 0) :
    ∃ u : ResidueField (integers σ), u^4 ≠ u := by
  have he : aeval (σ x) (poly R) = 0 := by rw [aeval_algHom_apply,hx,map_zero]
  obtain ⟨hu,_,hv⟩ := h (σ x) (member hR he)
  exact residue_witness σ hu hv

theorem splits (hR : Factor R) (h : Conditions R) (σ : E →ₐ[ℚ_[2]] ℂ_[2])
    (hs : ((poly R).map (algebraMap ℚ_[2] E)).Splits) :
    ∃ u : ResidueField (integers σ), u^4 ≠ u := by
  have hd : 0 < ((poly R).map (algebraMap ℚ_[2] E)).natDegree := by
    rw [natDegree_map_eq_of_injective (algebraMap ℚ_[2] E).injective,poly,
      natDegree_map_eq_of_injective (FaithfulSMul.algebraMap_injective ℤ ℚ_[2])]
    exact hR.degree
  obtain ⟨x,hx⟩ := hs.exists_eval_eq_zero (natDegree_pos_iff_degree_pos.mp hd).ne'
  rw [eval_map_algebraMap] at hx
  exact residue_of_root hR h σ hx

theorem splitting_field (hR : Factor R) (h : Conditions R) [IsSplittingField ℚ_[2] E (poly R)]
    (σ : E →ₐ[ℚ_[2]] ℂ_[2]) :
    ∃ u : ResidueField (integers σ), u^4 ≠ u :=
  splits hR h σ (IsSplittingField.splits E (poly R))

end Extension

#print axioms LocalFactor.degree
#print axioms LocalFactor.k_zero
#print axioms LocalFactor.residue_of_root
#print axioms LocalFactor.splitting_field
end LocalFactor

