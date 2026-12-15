import LocalDichotomy
import LocalModTwo
import LocalFactor

/-!
A single low-degree factor at two, or a simple test on the reduced
coefficients, suffices to sharpen the global bound.
-/
noncomputable section
open Real Polynomial TraceNormalize TraceRoots ChebUnit SweepHeight
open LocalScreen LocalDichotomy LocalPlaces LocalLayers LocalPadic
open scoped Classical
namespace LocalForce

def red (R : P) := R.map (Int.castRingHom (ZMod 2))

def obstruction (R : P) : Prop :=
  (red R).natDegree ≠ R.natDegree ∨ ¬IsCoprime (red R) (X^4-X) ∨
  (∃ Q : Polynomial ℚ_[2], 0 < Q.natDegree ∧ Q.natDegree ≤ 2 ∧ Q ∣ LocalFactor.poly R) ∨
  (∃ z ∈ LocalPlaces.roots R two, ‖z^4-z‖ < 1) ∨ ¬units R

variable {R : P} {B : ℝ}

lemma clear (hR : Factor R) (hu : units R) (hc : clean R) : ¬obstruction R := by
  obtain ⟨hd,he⟩ := LocalModTwo.mod_two hu
  rintro (h|h|⟨Q,hq,hs,hh⟩|⟨z,hz,ht⟩|h)
  · exact h hd
  · exact h he
  · exact hs.not_gt (LocalFactor.degree hR hc Q hq hh)
  · exact ht.ne (hc z hz).2.2
  · exact h hu

theorem force :
    ∃ B : ℝ, 0 < B ∧ ∀ R : P, Factor R → 2 < R.natDegree →
    H R ≤ ChebValue.value I + B / R.natDegree → obstruction R → short B R := by
  obtain ⟨B,hb,h⟩ := binary
  refine ⟨B,hb,?_⟩
  intro R hR hd he ht
  exact (h R hR hd he).resolve_right (fun g => clear hR g.1 g.2 ht)

def rate (R : P) (B : ℝ) := (2*log (R.natDegree:ℝ) - 2*log B)/R.natDegree

theorem consequences (hR : Factor R) (h : short B R) :
    (∑' p : Nat.Primes, localTerm R p) ≤ rate R B ∧
    (∀ a : ∀ p : Nat.Primes, Option (K p), (∑' p, excessSq R p (a p)) ≤ rate R B) ∧
    (∀ p : Nat.Primes, LocalLimit.error R p ≤ 1/(R.natDegree:ℝ) + sqrt (rate R B)) ∧
    (∀ p : Nat.Primes, (k R p:ℝ)^2 ≤ ((p.val:ℝ)+1) * R.natDegree *
      (1 + (2*log (R.natDegree:ℝ) - 2*log B) / log (p.val:ℝ))) := by
  have ht : disc R ≤ rate R B := (LocalScarcity.disc_le hR).trans h
  refine ⟨(LocalPlaces.total hR).tsum_eq.trans_le ht,
    fun a => (simultaneous hR a).2.trans ht,
    fun p => (LocalLimit.uniform hR p).trans (add_le_add le_rfl (sqrt_le_sqrt ht)),?_⟩
  intro p
  rw [sub_eq_add_neg]
  exact LocalScarcity.bound hR (C := -(2*log B)) (by rwa [← sub_eq_add_neg]) p

#print axioms clear
#print axioms force
#print axioms consequences
end LocalForce
