import LocalResultant
import LocalLayers

/-! Each root whose normalized evaluation is small contributes
a definite amount to the log resultant. -/
noncomputable section
open Real Polynomial TraceRoots TraceNormalize LocalChord LocalPadic
open LocalResultant
open scoped Classical
namespace LocalCharge

variable {R S : P}

section Field
variable (F : Type*) [NormedField F] [CharZero F] [IsUltrametricDist F] [IsAlgClosed F]

theorem row (hR : Factor R) (hS : Factor S) (hne : R ≠ S)
    (z : F) (hz : z ∈ (R.aroots F).toFinset) :
    (∑ w ∈ (S.aroots F).toFinset, kernel z w) =
      S.natDegree * log (m z) - log ‖aeval z S‖ := by
  have he (w : F) (hw : w ∈ (S.aroots F).toFinset) :
      kernel z w = log (m z) + log (m w) - log ‖z-w‖ := by
    rw [kernel, if_neg (separate F hR hS hne z hz w hw)]
  have hs : (∑ w ∈ (S.aroots F).toFinset, log (m w)) = -log ‖(S.leadingCoeff:F)‖ :=
    eq_neg_of_add_eq_zero_right (LocalGauss.gauss F hS)
  obtain ⟨ha,hb⟩ := mul_ne_zero_iff.mp (nonzero F hR hS hne z hz)
  rw [Finset.sum_congr rfl he,Finset.sum_sub_distrib,Finset.sum_add_distrib,
    Finset.sum_const,nsmul_eq_mul,LocalDiscr.card F hS,hs,eval_prod F hS,norm_mul,
    log_mul (norm_ne_zero_iff.mpr ha) (norm_ne_zero_iff.mpr hb),
    log_prod F _ (Finset.prod_ne_zero_iff.mp hb)]
  ring

theorem lower (hR : Factor R) (hS : Factor S) (hne : R ≠ S) {t : ℝ} (ht : 0 < t)
    (z : F) (hz : z ∈ (R.aroots F).toFinset)
    (he : ‖aeval z S‖ ≤ (1/t) * (m z)^S.natDegree) :
    log t ≤ ∑ w ∈ (S.aroots F).toFinset, kernel z w := by
  have hn : aeval z S ≠ 0 := by rw [eval_prod F hS]; exact nonzero F hR hS hne z hz
  have hh := log_le_log (norm_pos_iff.mpr hn) he
  rw [one_div,log_mul (inv_pos.mpr ht).ne' (pow_ne_zero _ (pos z).ne'),
      log_inv,log_pow] at hh
  rw [row F hR hS hne z hz]
  linarith
lemma lower_cast (hR : Factor R) (hS : Factor S) (hne : R ≠ S) {t : ℝ} (ht : 0 < t)
    (z : F) (hz : z ∈ (R.aroots F).toFinset)
    (he : ‖Polynomial.eval z (S.map (Int.castRingHom F))‖ ≤ (1/t) * (m z)^S.natDegree) :
    log t ≤ ∑ w ∈ (S.aroots F).toFinset, kernel z w := by
  apply lower F hR hS hne ht z hz
  rwa [← eval_map_algebraMap]
end Field

theorem bound (hR : Factor R) (hS : Factor S) (hne : R ≠ S)
    (p : Nat.Primes) (T : Finset (K p)) (hT : T ⊆ LocalPlaces.roots R p)
    {t : ℝ} (ht : 0 < t)
    (he : ∀ z ∈ T, ‖aeval z S‖ ≤ (1/t) * (m z)^S.natDegree) :
    T.card * log t ≤ term R S p := by
  have h (z : K p) (hz : z ∈ T) :
      log t ≤ ∑ w ∈ LocalPlaces.roots S p, kernel z w := by
    have eq : (aeval z S : K p) = (Polynomial.eval z (S.map (algebraMap ℤ (K p)))) := by
      rw [eval_map_algebraMap]
    refine lower_cast (K p) hR hS hne ht z (hT hz) ?_
    have eh := he z hz
    rw [eq] at eh
    have e : algebraMap ℤ (K p) = Int.castRingHom (K p) := Subsingleton.elim _ _
    rwa [e] at eh
  rw [← nsmul_eq_mul,← Finset.sum_const]
  exact (Finset.sum_le_sum h).trans (Finset.sum_le_sum_of_subset_of_nonneg hT
    (fun z _ _ => Finset.sum_nonneg fun w _ => kernel_nonneg z w))

theorem sum (hR : Factor R) (hS : Factor S) (hne : R ≠ S) (A : Finset Nat.Primes) :
    ∑ p ∈ A, term R S p ≤ log |((resultant R S R.natDegree S.natDegree:ℤ):ℝ)| := by
  have ht := LocalResultant.product_formula hR hS hne
  rw [← ht.tsum_eq]
  apply ht.summable.sum_le_tsum A
  intro p _
  exact Finset.sum_nonneg fun z _ => Finset.sum_nonneg fun w _ => kernel_nonneg z w

#print axioms row
#print axioms lower
#print axioms bound
#print axioms LocalCharge.sum
end LocalCharge
