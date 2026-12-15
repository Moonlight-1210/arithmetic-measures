import LocalEnergy
import LocalPadic
import SweepLimit

/-! Simultaneous local control over all rational primes. A center
may be chosen independently at every prime, and may depend on the
polynomial. Removing the contribution of at most one root per
place makes the sum finite. -/
noncomputable section
open Real TraceRoots TraceNormalize LocalChord LocalEnergy LocalPadic
open Filter
open scoped Classical Topology
namespace LocalPlaces

abbrev orbitSet (F : Type*) [NormedField F] (R : P) := (R.aroots F).toFinset

abbrev roots (R : P) (p : Nat.Primes) := orbitSet (K p) R

def disc (R : P) := log |(R.discr:ℝ)| / (R.natDegree:ℝ)^2

def localTerm (R : P) (p : Nat.Primes) := cost (roots R p) / (R.natDegree:ℝ)^2

def avg (R : P) (p : Nat.Primes) (a : Option (K p)) :=
  mass (roots R p) a / R.natDegree

def excessSq (R : P) (p : Nat.Primes) (a : Option (K p)) :=
  (max 0 (avg R p a - 1 / R.natDegree)) ^ 2

variable {R : P}

theorem total (hR : Factor R) : HasSum (localTerm R) (disc R) := by
  have ht := (product_formula _ (ChebOrbit.discr_ne hR)).div_const ((R.natDegree:ℝ)^2)
  have eq : localTerm R = (fun p : Nat.Primes => -log ‖(R.discr:K p)‖ / (R.natDegree:ℝ)^2) :=
    funext fun p => congrArg (fun t : ℝ => t / (R.natDegree:ℝ)^2) (exact_cost (K p) hR)
  rw [eq]
  exact ht

lemma local_nonneg (R : P) (p : Nat.Primes) : 0 ≤ localTerm R p :=
  div_nonneg (nn _) (sq_nonneg _)

theorem local_le (hR : Factor R) (p : Nat.Primes) : localTerm R p ≤ disc R := by
  have ht := total hR
  rw [← ht.tsum_eq]
  exact ht.summable.le_tsum p (fun j _ => local_nonneg R j)

theorem piece (hR : Factor R) (p : Nat.Primes) (a : Option (K p)) :
    excessSq R p a ≤ localTerm R p := by
  have hd := ChebOrbit.pos hR
  rw [excessSq,avg,← sub_div,← zero_div (R.natDegree:ℝ),max_div_div_right hd.le,div_pow,
    localTerm]
  exact div_le_div_of_nonneg_right (excess _ _) (sq_nonneg _)

theorem simultaneous (hR : Factor R) (a : ∀ p : Nat.Primes, Option (K p)) :
    Summable (fun p => excessSq R p (a p)) ∧
    (∑' p, excessSq R p (a p)) ≤ disc R := by
  have ht := total hR
  have hs := Summable.of_nonneg_of_le (f:=localTerm R) (g:=fun p => excessSq R p (a p))
    (fun p => sq_nonneg _) (fun p => piece hR p (a p)) ht.summable
  exact ⟨hs,(hs.tsum_le_tsum (fun p => piece hR p (a p)) ht.summable).trans_eq ht.tsum_eq⟩

theorem uniform (hR : Factor R) (p : Nat.Primes) (a : Option (K p)) :
    0 ≤ avg R p a ∧ avg R p a ≤ 1/R.natDegree + sqrt (disc R) := by
  refine ⟨div_nonneg (Finset.sum_nonneg fun z _ => weight_nn z a) (Nat.cast_nonneg _),?_⟩
  have ht := sqrt_le_sqrt ((piece hR p a).trans (local_le hR p))
  rw [excessSq,sqrt_sq (le_max_left _ _)] at ht
  exact sub_le_iff_le_add'.mp ((le_max_right _ _).trans ht)

variable {r : ℕ → P}

theorem limit (hr : ∀ n, Factor (r n))
    (hd : Tendsto (fun n => ((r n).natDegree:ℝ)) atTop atTop)
    (ht : Tendsto (fun n => disc (r n)) atTop (𝓝 0))
    (p : ℕ → Nat.Primes) (a : ∀ n, Option (K (p n))) :
    Tendsto (fun n => avg (r n) (p n) (a n)) atTop (𝓝 0) := by
  have hu := ((tendsto_const_nhds (x:=(1:ℝ))).div_atTop hd).add ht.sqrt
  rw [sqrt_zero,add_zero] at hu
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu
    (fun n => (uniform (hr n) _ _).1) (fun n => (uniform (hr n) _ _).2)

theorem small {F : ℂ → ℂ} (hF : Differentiable ℂ F)
    (hr : ∀ n, Factor (r n)) (hinj : Function.Injective r)
    (ht : Tendsto (fun n => SweepLimit.score F (r n)) atTop (𝓝 (ChebUnit.value F))) :
    Tendsto (fun n => ((r n).natDegree:ℝ)) atTop atTop ∧
    Tendsto (fun n => disc (r n)) atTop (𝓝 0) := by
  obtain ⟨μ,J,_,h⟩ := SweepLimit.global_orbits hF
  obtain ⟨_,hh,_,_,he⟩ := h r hr hinj ht
  exact ⟨SweepHeight.degree hr hinj hh,he⟩

theorem moving {F : ℂ → ℂ} (hF : Differentiable ℂ F)
    (hr : ∀ n, Factor (r n)) (hinj : Function.Injective r)
    (ht : Tendsto (fun n => SweepLimit.score F (r n)) atTop (𝓝 (ChebUnit.value F)))
    (p : ℕ → Nat.Primes) (a : ∀ n, Option (K (p n))) :
    Tendsto (fun n => avg (r n) (p n) (a n)) atTop (𝓝 0) :=
  limit hr (small hF hr hinj ht).1 (small hF hr hinj ht).2 p a

#print axioms total
#print axioms simultaneous
#print axioms uniform
#print axioms limit
#print axioms moving
end LocalPlaces
