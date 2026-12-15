import LocalScreen

/-!
Reduction of the four integral unit-resultant tests. Neither irreducibility
nor a lower bound on the degree of the tested polynomial is needed.
-/
noncomputable section
open Polynomial TraceRoots TraceNormalize LocalScreen
namespace LocalModTwo

variable {R p : P} {A : Type*} [CommRing A] [Nontrivial A]

/-- An integral Bézout identity, also valid for nonmonic test polynomials. -/
theorem coprime (hu : passes R p) (hd : R.natDegree ≠ 0 ∨ p.natDegree ≠ 0) :
    IsCoprime R p := by
  obtain ⟨a, b, _, _, he⟩ := exists_mul_add_mul_eq_C_resultant R p le_rfl le_rfl hd
  unfold passes at hu
  rcases (abs_eq (by norm_num : (0:ℤ) ≤ 1)).mp hu with h | h
  · rw [h, map_one] at he
    exact ⟨a, b, by rw [mul_comm a, mul_comm b, he]⟩
  · rw [h, map_neg, map_one] at he
    exact ⟨-a, -b, by rw [neg_mul, neg_mul, ← neg_add, mul_comm a, mul_comm b, he, neg_neg]⟩

/-- A drop of degree of the test forces preservation of the tested degree. -/
theorem degree_of_drop (φ : ℤ →+* A) (hu : passes R p)
    (hd : (p.map φ).natDegree < p.natDegree) :
    (R.map φ).natDegree = R.natDegree := by
  refine le_antisymm natDegree_map_le (le_of_not_gt fun h => ?_)
  have he := resultant_eq_zero_of_lt_lt _ _ _ _ h hd
  rw [resultant_map_map] at he
  unfold passes at hu
  rcases (abs_eq (by norm_num : (0:ℤ) ≤ 1)).mp hu with e | e <;> simp [e] at he

theorem integral (hu : units R) : IsCoprime R (X * (X-1) * LocalFive.q) := by
  obtain ⟨h₀,h₁,_,hq⟩ := hu
  exact ((coprime h₀ (Or.inr (by simp))).mul_right
    (coprime h₁ (Or.inr (by rw [degree_one]; decide)))).mul_right
    (coprime hq (Or.inr (by rw [LocalFive.degree]; decide)))

lemma product_identity : X * (X-1) * LocalFive.q = (X^4-X : P) +
    C 2 * (2*X^4 - 5*X^3 + 3*X^2) := by
  unfold LocalFive.q
  norm_num
  ring

theorem base_change (φ : ℤ →+* A) (h₂ : φ 2 = 0) (hu : units R) :
    (R.map φ).natDegree = R.natDegree ∧ IsCoprime (R.map φ) (X^4-X) := by
  constructor
  · apply degree_of_drop φ hu.2.2.1
    rw [degree_half, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C, h₂]
    simp
  have h := (integral hu).map (Polynomial.mapRingHom φ)
  change IsCoprime (R.map φ) ((X * (X-1) * LocalFive.q : P).map φ) at h
  rw [product_identity, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, h₂] at h
  simpa using h

theorem no_root (φ : ℤ →+* A) (h₂ : φ 2 = 0) (hu : units R)
    (z : A) (hz : z^4 = z) : (R.map φ).eval z ≠ 0 := by
  intro he
  obtain ⟨a,b,h⟩ := (base_change φ h₂ hu).2
  have hh := congrArg (Polynomial.eval z) h
  simp [he,hz] at hh

theorem mod_two (hu : units R) :
    (R.map (Int.castRingHom (ZMod 2))).natDegree = R.natDegree ∧
    IsCoprime (R.map (Int.castRingHom (ZMod 2))) (X^4-X) :=
  base_change _ (by decide) hu

theorem reduction (_hR : Factor R) (_hd : 2 < R.natDegree) (hu : units R) :
    (R.map (Int.castRingHom (ZMod 2))).natDegree = R.natDegree ∧
    IsCoprime (R.map (Int.castRingHom (ZMod 2))) (X^4-X) :=
  mod_two hu

#print axioms degree_of_drop
#print axioms integral
#print axioms base_change
#print axioms no_root
#print axioms mod_two
#print axioms reduction
end LocalModTwo

