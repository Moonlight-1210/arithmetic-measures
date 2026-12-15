import LocalWeak
import LocalPlaces
import LocalPolyRate
import RadialSingleLog

/-! At each prime the distributions of chordal distance profiles
converge to a point mass at the Gauss profile. The normalized polynomial
profiles have the same conclusion for all bounded continuous tests.
The finite estimates are uniform even for moving primes. -/
noncomputable section
open Real MeasureTheory Filter TraceNormalize TraceRoots LocalChord LocalEnergy LocalPadic
open LocalPlaces LocalProfile
open scoped Classical Topology
namespace LocalLimit

variable {R : P} {F : ℂ → ℂ}

lemma card (hR : Factor R) (p : Nat.Primes) : (roots R p).card = R.natDegree :=
  LocalDiscr.card (K p) hR

lemma ne (hR : Factor R) (p : Nat.Primes) : (roots R p).Nonempty :=
  Finset.card_pos.mp (by rw [card hR p]; exact hR.degree)

def error (R : P) (p : Nat.Primes) := 1 / (R.natDegree:ℝ) + sqrt (localTerm R p)

theorem polynomial (hR : Factor R) (p : Nat.Primes) (P : Polynomial (K p)) :
    0 ≤ P.supNorm - (∑ z ∈ roots R p, profile z P) / R.natDegree ∧
    P.supNorm - (∑ z ∈ roots R p, profile z P) / R.natDegree ≤
      P.supNorm * P.natDegree * error R p := by
  have hh := LocalPolyRate.average_eval (ne hR p) P
  rw [card hR p,add_div] at hh
  rwa [error,localTerm,Real.sqrt_div (LocalEnergy.nn _),sqrt_sq (Nat.cast_nonneg _)]

theorem uniform (hR : Factor R) (p : Nat.Primes) :
    error R p ≤ 1 / (R.natDegree:ℝ) + sqrt (disc R) :=
  add_le_add le_rfl (sqrt_le_sqrt (local_le hR p))

theorem finite (hF : Differentiable ℂ F) :
    ∃ A D : ℝ, 0 < A ∧ 4 ≤ D ∧ ∀ R : P, Factor R → D ≤ (R.natDegree:ℝ) →
    SweepLimit.score F R ≤ ChebUnit.value F + exp (-sqrt R.natDegree) →
    (∑' p : Nat.Primes, localTerm R p) ≤ A / log R.natDegree ∧
    ∀ p : Nat.Primes, error R p ≤ 1/(R.natDegree:ℝ) + sqrt (A / log R.natDegree) := by
  obtain ⟨A,D,ha,hd,h⟩ := RadialSingleLog.expanded hF
  refine ⟨A,D,ha,hd,?_⟩
  intro R hR hD he
  have ht := h R hR hD he
  rw [add_div] at ht
  have hn := TraceArcsine.lead_nonneg hR.irred.ne_zero
  have hu : disc R ≤ A / log R.natDegree := by
    unfold disc
    linarith [show 0 ≤ 2 * logLead R / (R.natDegree:ℝ)^2 by positivity,
      sq_nonneg (SweepHeight.loss R)]
  exact ⟨(LocalPlaces.total hR).tsum_eq.trans_le hu,fun p =>
    (uniform hR p).trans (add_le_add le_rfl (sqrt_le_sqrt hu))⟩

variable {r : ℕ → P}

lemma coordinates (hF : Differentiable ℂ F) (hr : ∀ n, Factor (r n))
    (hinj : Function.Injective r)
    (ht : Tendsto (fun n => SweepLimit.score F (r n)) atTop (𝓝 (ChebUnit.value F)))
    (p : Nat.Primes) (a : Option (K p)) :
    Tendsto (fun n => (∑ z ∈ roots (r n) p, weight z a) / (roots (r n) p).card)
      atTop (𝓝 0) := by
  apply (moving hF hr hinj ht (fun _ => p) (fun _ => a)).congr'
  exact Eventually.of_forall fun n => by simp only [card (hr n) p,avg,mass]

theorem weak (hF : Differentiable ℂ F) (hr : ∀ n, Factor (r n))
    (hinj : Function.Injective r)
    (ht : Tendsto (fun n => SweepLimit.score F (r n)) atTop (𝓝 (ChebUnit.value F)))
    (p : Nat.Primes) :
    Tendsto (fun n => LocalWeak.law (roots (r n) p) (ne (hr n) p)) atTop
      (𝓝 (LocalWeak.gauss (K p))) :=
  LocalWeak.weak _ (coordinates hF hr hinj ht p)

theorem tests (hF : Differentiable ℂ F) (hr : ∀ n, Factor (r n))
    (hinj : Function.Injective r)
    (ht : Tendsto (fun n => SweepLimit.score F (r n)) atTop (𝓝 (ChebUnit.value F)))
    (p : Nat.Primes) (g : BoundedContinuousFunction (Polynomial (K p) → ℝ) ℝ) :
    Tendsto (fun n => (∑ z ∈ roots (r n) p, g (profile z)) / (r n).natDegree)
      atTop (𝓝 (g (gauss (K p)))) := by
  let f : C(Option (K p) → ℝ, Polynomial (K p) → ℝ) := ⟨extend,continuous_extend⟩
  have h := LocalWeak.test (fun n => ne (hr n) p) (coordinates hF hr hinj ht p)
    (g.compContinuous f)
  change Tendsto (fun n => (∑ z ∈ roots (r n) p, g (extend (chord z))) /
    (roots (r n) p).card) atTop (𝓝 (g (extend (fun _ => 1)))) at h
  simp only [at_chord,at_one,card (hr _) p] at h
  exact h

#print axioms polynomial
#print axioms finite
#print axioms weak
#print axioms tests
end LocalLimit
