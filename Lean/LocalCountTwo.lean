import LocalCharge
import LocalBinary
import LocalScreen

/-! The three rational anchors charge at least log 2 per 2-adically
rational conjugate, using only the local terms of their resultants. -/
noncomputable section
open Real Polynomial TraceRoots TraceNormalize LocalChord LocalPadic
open LocalScreen (two)
open LocalResultant (term)
open scoped Classical
namespace LocalCountTwo

variable {R p : P}

lemma different (hd : 1 < R.natDegree) (hp : p.natDegree = 1) : R ≠ p :=
  fun h => hd.ne (hp.symm.trans (congrArg natDegree h.symm))

section
variable (F : Type*) [NormedField F] [CharZero F]

lemma zero : (0:F) ∈ (X : P).aroots F :=
  mem_aroots.mpr ⟨X_ne_zero, aeval_X _⟩

lemma one : (1:F) ∈ (X-1 : P).aroots F := by
  apply mem_aroots.mpr
  exact ⟨ChebLow.one.factor.irred.ne_zero, by rw [map_sub,aeval_X,map_one,sub_self]⟩

lemma half : (1/2:F) ∈ (C 2*X-1 : P).aroots F := by
  apply mem_aroots.mpr
  refine ⟨ChebLow.half.factor.irred.ne_zero, ?_⟩
  rw [map_sub,map_mul,aeval_C,aeval_X,map_one]
  norm_num

variable [IsUltrametricDist F] [IsAlgClosed F]

lemma charge (hR : Factor R) (hp : Factor p) (hne : R ≠ p)
    {z : F} (hz : z ∈ (R.aroots F).toFinset)
    {w : F} (hw : w ∈ p.aroots F) (h : chord z (some w) ≤ 1/2) :
    log 2 ≤ ∑ a ∈ (p.aroots F).toFinset, kernel z a := by
  have hw' := Multiset.mem_toFinset.mpr hw
  have hs := LocalResultant.separate F hR hp hne z hz w hw'
  apply le_trans _ (Finset.single_le_sum (fun a _ => kernel_nonneg z a) hw')
  apply LocalClusters.depth_le hs
  rwa [exp_neg,exp_log (by norm_num : (0:ℝ) < 2),← one_div]

end

def row (z : K two) (p : P) := ∑ w ∈ LocalPlaces.roots p two, kernel z w

lemma row_nn (z : K two) (p : P) : 0 ≤ row z p :=
  Finset.sum_nonneg fun w _ => kernel_nonneg z w

theorem point (hR : Factor R) (hd : 1 < R.natDegree) {z : K two}
    (hz : z ∈ LocalPlaces.roots R two) (hq : LocalResidue.rational 2 z) :
    log 2 ≤ row z X + row z (X-1) + row z (C 2*X-1) := by
  have h₀ := row_nn z X
  have h₁ := row_nn z (X-1)
  have h₂ := row_nn z (C 2*X-1)
  rcases LocalBinary.nearby hq with h|h|h
  · have hu : log 2 ≤ row z X := charge (K two) hR ChebLow.zero.factor
      (different hd natDegree_X) hz (zero (K two)) h
    linarith
  · have hu : log 2 ≤ row z (X-1) := charge (K two) hR ChebLow.one.factor
      (different hd LocalScreen.degree_one) hz (one (K two)) h
    linarith
  have hu : log 2 ≤ row z (C 2*X-1) := charge (K two) hR ChebLow.half.factor
    (different hd LocalScreen.degree_half) hz (half (K two)) h
  linarith

theorem local_bound (hR : Factor R) (hd : 1 < R.natDegree) :
    (LocalLayers.k R two : ℝ) * log 2 ≤
      term R X two + term R (X-1) two + term R (C 2*X-1) two := by
  rw [LocalLayers.k, ← nsmul_eq_mul, ← Finset.sum_const]
  have hsum : (∑ z ∈ LocalPlaces.roots R two,
      (row z X + row z (X-1) + row z (C 2*X-1))) =
      term R X two + term R (X-1) two + term R (C 2*X-1) two := by
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    rfl
  rw [← hsum]
  refine le_trans (Finset.sum_le_sum ?_) (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.filter_subset _ _) (fun z _ _ => add_nonneg
      (add_nonneg (row_nn z _) (row_nn z _)) (row_nn z _)))
  intro z hz
  exact point hR hd (Finset.mem_filter.mp hz).1 (Finset.mem_filter.mp hz).2

theorem bound (hR : Factor R) (hd : 1 < R.natDegree) :
    (LocalLayers.k R two : ℝ) * log 2 ≤
      log |((resultant R X R.natDegree (X:P).natDegree : ℤ):ℝ)| +
      log |((resultant R (X-1) R.natDegree (X-1:P).natDegree : ℤ):ℝ)| +
      log |((resultant R (C 2*X-1) R.natDegree (C 2*X-1:P).natDegree : ℤ):ℝ)| := by
  have h (p : P) (hp : Factor p) (hn : p.natDegree = 1) :
      term R p two ≤ log |((resultant R p R.natDegree p.natDegree : ℤ):ℝ)| := by
    simpa only [Finset.sum_singleton] using
      LocalCharge.sum hR hp (different hd hn) {two}
  exact (local_bound hR hd).trans (add_le_add (add_le_add (h _ ChebLow.zero.factor natDegree_X)
    (h _ ChebLow.one.factor LocalScreen.degree_one)) (h _ ChebLow.half.factor LocalScreen.degree_half))

#print axioms charge
#print axioms point
#print axioms local_bound
#print axioms bound
end LocalCountTwo

