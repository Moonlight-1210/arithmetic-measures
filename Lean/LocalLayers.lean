import LocalResidue
import LocalPacking
import LocalPlaces

/-!
Simultaneous bounds on the number of p-adically rational conjugates.
The depths are arbitrary and independent at the different primes.
-/
noncomputable section
open Real LocalPadic LocalResidue LocalChord TraceRoots TraceNormalize
open scoped Classical
namespace LocalLayers

def k (R : P) (p : Nat.Primes) : ℕ := (inside (LocalPlaces.roots R p)).card

def m (p : Nat.Primes) (n : ℕ) : ℕ := (p.val+1)*p.val^n

def cells (R : P) (p : Nat.Primes) (n : ℕ) : Color p.val n → Finset (K p) :=
  slice (LocalPlaces.roots R p) n

variable {R : P}

lemma k_le (hR : Factor R) (p : Nat.Primes) : k R p ≤ R.natDegree :=
  (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq (LocalDiscr.card (K p) hR)

lemma root_eq (R : P) (p : Nat.Primes) :
    LocalPlaces.roots R p = (R.aroots (K p)).toFinset := by
  unfold LocalPlaces.roots LocalPlaces.orbitSet
  simp only [Polynomial.aroots_def]
  congr 3
  exact Subsingleton.elim _ _

lemma sub_roots (R : P) (p : Nat.Primes) (n : ℕ) (i : Color p.val n) :
    cells R p n i ⊆ (R.aroots (K p)).toFinset := by
  rw [← root_eq R p]
  exact LocalResidue.subset _ _ _

lemma log_nonneg (p : Nat.Primes) : 0 ≤ log (p.val:ℝ) :=
  Real.log_nonneg (by exact_mod_cast p.property.one_lt.le)

theorem layers (hR : Factor R) (S : Finset Nat.Primes) (N : Nat.Primes → ℕ) :
    ∑ p ∈ S, ∑ n ∈ Finset.range (N p),
      log (p.val:ℝ) * ((k R p : ℝ)^2 / m p n - k R p) ≤ log |(R.discr:ℝ)| := by
  exact LocalPacking.layers (ι:=fun p n => Color p.val n) (I:=fun _ _ => Finset.univ)
    (T:=cells R) (r:=fun p => log (p.val:ℝ)) (k:=k R) (m:=m) (S:=S) (N:=N) hR
    (fun p _ n _ i _ => sub_roots R p n i)
    (fun p _ n _ => LocalResidue.disjoint (LocalPlaces.roots R p) n)
    (fun p _ n _ i _ z hz w hw _ =>
      LocalResidue.diam (LocalPlaces.roots R p) n i z hz w hw)
    (fun p _ => log_nonneg p)
    (fun p _ n _ => LocalResidue.size (LocalPlaces.roots R p) n)
    (fun p _ n _ => (LocalResidue.count p.val n).le)

theorem sharp (hR : Factor R) (S : Finset Nat.Primes) (N : Nat.Primes → ℕ) :
    ∑ p ∈ S, ∑ n ∈ Finset.range (N p),
      log (p.val:ℝ) * LocalPacking.collisions (k R p) (m p n) ≤ log |(R.discr:ℝ)| := by
  exact LocalPacking.sharp_layers (ι:=fun p n => Color p.val n) (I:=fun _ _ => Finset.univ)
    (T:=cells R) (r:=fun p => log (p.val:ℝ)) (k:=k R) (m:=m) (S:=S) (N:=N) hR
    (fun p _ n _ i _ => sub_roots R p n i)
    (fun p _ n _ => LocalResidue.disjoint (LocalPlaces.roots R p) n)
    (fun p _ n _ i _ z hz w hw _ =>
      LocalResidue.diam (LocalPlaces.roots R p) n i z hz w hw)
    (fun p _ => log_nonneg p)
    (fun p _ n _ => LocalResidue.size (LocalPlaces.roots R p) n)
    (fun p _ n _ => (LocalResidue.count p.val n).le)

/-- The coefficient tends to p/(p²-1) as the depth tends to infinity. -/
def coefficient (p : Nat.Primes) (N : ℕ) : ℝ :=
  (p.val:ℝ) / ((p.val:ℝ)^2-1) * (1 - 1 / (p.val:ℝ)^N)

lemma geometric (p : Nat.Primes) (N : ℕ) :
    ∑ n ∈ Finset.range N, 1 / (m p n:ℝ) = coefficient p N := by
  have hp : 1 < (p.val:ℝ) := by exact_mod_cast p.property.one_lt
  have ht : 0 < (p.val:ℝ) := zero_lt_one.trans hp
  have hs : 0 < (p.val:ℝ)^2-1 := by nlinarith
  induction N with
  | zero => simp [coefficient]
  | succ N ih =>
    rw [Finset.sum_range_succ,ih,coefficient,coefficient,m,pow_succ (p.val:ℝ)]
    push_cast
    field_simp
    ring

theorem bound (hR : Factor R) (S : Finset Nat.Primes) (N : Nat.Primes → ℕ) :
    ∑ p ∈ S, log (p.val:ℝ) *
      (coefficient p (N p) * (k R p:ℝ)^2 - (N p:ℝ) * k R p) ≤ log |(R.discr:ℝ)| := by
  refine le_trans (le_of_eq ?_) (layers hR S N)
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← Finset.mul_sum,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_range,
    nsmul_eq_mul,← geometric,Finset.sum_mul]
  simp only [div_eq_mul_inv,one_mul,mul_comm ((m p _:ℝ)⁻¹)]

#print axioms LocalLayers.sharp
#print axioms LocalLayers.bound

#print axioms LocalLayers.k_le
#print axioms LocalLayers.layers
end LocalLayers

