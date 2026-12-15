import LocalFive
import LocalFour
import LocalUnits
import LocalLayers

/-!
Four unit resultants and the resulting exclusion over the prime two.
All four equalities are conditions on ordinary integers.
-/

noncomputable section
open Real Polynomial TraceRoots TraceNormalize ChebUnit SweepHeight RadialRefund
open scoped Classical
namespace LocalScreen

abbrev two : Nat.Primes := ⟨2,Nat.prime_two⟩

def passes (R p : P) : Prop := |resultant R p R.natDegree p.natDegree| = 1

def units (R : P) : Prop :=
  passes R X ∧ passes R (X-1) ∧ passes R (C 2*X-1) ∧ passes R LocalFive.q

def clean (R : P) : Prop :=
  ∀ z ∈ LocalPlaces.roots R two, ‖z‖ = 1 ∧ ‖z-1‖ = 1 ∧ ‖z^4-z‖ = 1

variable {R p : P}

lemma degree_one : (X-1 : P).natDegree = 1 := by
  simpa using natDegree_X_sub_C (1 : ℤ)

lemma degree_half : (C (2:ℤ)*X-1).natDegree = 1 := by
  rw [natDegree_sub_eq_left_of_natDegree_lt
    (by rw [natDegree_C_mul (by norm_num)]; simp),natDegree_C_mul (by norm_num),natDegree_X]

lemma different (hd : 2 < R.natDegree) (hp : p.natDegree ≤ 2) : R ≠ p :=
  fun e => (hp.trans_lt hd).ne (congrArg natDegree e.symm)

theorem avoid (K : Type*) [NormedField K] [CharZero K] [IsUltrametricDist K]
    [IsAlgClosed K] (h2 : ‖(2:K)‖ < 1) (hR : Factor R) (hd : 2 < R.natDegree)
    (hu : units R) (z : K) (root : z ∈ (R.aroots K).toFinset) :
    ‖z‖ = 1 ∧ ‖z-1‖ = 1 ∧ ‖z^4-z‖ = 1 := by
  obtain ⟨h₀,h₁,h₂,hq⟩ := hu
  exact LocalFour.avoid h2
    (LocalUnits.norm K hR ChebLow.zero.factor (different hd (by simp)) h₀ root)
    (LocalUnits.norm K hR ChebLow.one.factor (different hd (by rw [degree_one]; decide)) h₁ root)
    (LocalUnits.norm K hR ChebLow.half.factor (different hd (by rw [degree_half]; decide)) h₂ root)
    (LocalUnits.norm K hR LocalFive.factor (different hd LocalFive.degree.le) hq root)

theorem reduction (hR : Factor R) (hd : 2 < R.natDegree) (hu : units R) : clean R := by
  have h2 : ‖(2:ℂ_[2])‖ < 1 := by
    have he := LocalPadic.norm_prime 2
    norm_num at he
    rw [he]
    norm_num
  exact avoid ℂ_[2] h2 hR hd hu

#print axioms avoid
#print axioms reduction
end LocalScreen
