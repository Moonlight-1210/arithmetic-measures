import LocalEnergy
import LocalPadic
import LocalPlaces
import ChebPair
import RadialRate

/-!
The interaction of two distinct orbits at finite places. Each local
sum is exactly the negative logarithm of the norm of the resultant.
The normalization in the global statements divides by both degrees.
-/
noncomputable section
open Real Filter Polynomial TraceRoots TraceNormalize LocalChord
open scoped Classical Topology LocalPadic
namespace LocalResultant

variable {R S : P}

section Algebra
variable (K : Type*) [NormedField K] [CharZero K] [IsAlgClosed K]

lemma eval_prod (hS : Factor S) (z : K) :
    aeval z S = (S.leadingCoeff:K) * ∏ w ∈ (S.aroots K).toFinset, (z-w) := by
  let φ := algebraMap ℤ K
  have hh := (IsAlgClosed.splits (S.map φ)).eval_eq_prod_roots z
  rw [leadingCoeff_map_of_injective (FaithfulSMul.algebraMap_injective ℤ K)] at hh
  unfold φ at hh
  rw [eval_map_algebraMap] at hh
  rw [Finset.prod,Multiset.toFinset_val,Multiset.dedup_eq_self.mpr (LocalDiscr.simple K hS)]
  exact hh

lemma resultant_prod (hR : Factor R) (hS : Factor S) :
    ((Polynomial.resultant R S R.natDegree S.natDegree:ℤ):K) =
      (R.leadingCoeff:K)^S.natDegree * ∏ z ∈ (R.aroots K).toFinset,
        ((S.leadingCoeff:K) * ∏ w ∈ (S.aroots K).toFinset, (z-w)) := by
  let φ := algebraMap ℤ K
  have hφ : Function.Injective φ := FaithfulSMul.algebraMap_injective ℤ K
  have hr := resultant_eq_prod_eval (R.map φ) (S.map φ) S.natDegree natDegree_map_le
    (IsAlgClosed.splits _)
  rw [natDegree_map_eq_of_injective hφ,resultant_map_map,leadingCoeff_map_of_injective hφ] at hr
  unfold φ at hr
  simp only [eval_map_algebraMap] at hr
  simp_rw [← eval_prod K hS]
  rw [Finset.prod,Multiset.toFinset_val,Multiset.dedup_eq_self.mpr (LocalDiscr.simple K hR)]
  exact hr

lemma nonzero (hR : Factor R) (hS : Factor S) (hne : R ≠ S) :
    ∀ z ∈ (R.aroots K).toFinset,
      (S.leadingCoeff:K) * (∏ w ∈ (S.aroots K).toFinset, (z-w)) ≠ 0 := by
  have hn : ((Polynomial.resultant R S R.natDegree S.natDegree:ℤ):K) ≠ 0 :=
    Int.cast_ne_zero.mpr (ChebPair.resultant_log hR hS hne).1
  rw [resultant_prod K hR hS] at hn
  exact Finset.prod_ne_zero_iff.mp (mul_ne_zero_iff.mp hn).2

lemma separate (hR : Factor R) (hS : Factor S) (hne : R ≠ S)
    (z : K) (hz : z ∈ (R.aroots K).toFinset) (w : K) (hw : w ∈ (S.aroots K).toFinset) :
    z ≠ w :=
  sub_ne_zero.mp (Finset.prod_ne_zero_iff.mp
    (mul_ne_zero_iff.mp (nonzero K hR hS hne z hz)).2 w hw)

omit [CharZero K] [IsAlgClosed K] in
lemma log_prod {T : Finset K} (f : K → K) (hn : ∀ z ∈ T, f z ≠ 0) :
    log ‖∏ z ∈ T, f z‖ = ∑ z ∈ T, log ‖f z‖ := by
  rw [norm_prod,Real.log_prod (fun z hz => norm_ne_zero_iff.mpr (hn z hz))]

lemma resultant_log (hR : Factor R) (hS : Factor S) (hne : R ≠ S) :
    log ‖((Polynomial.resultant R S R.natDegree S.natDegree:ℤ):K)‖ =
      S.natDegree * log ‖(R.leadingCoeff:K)‖ + R.natDegree * log ‖(S.leadingCoeff:K)‖ +
      ∑ z ∈ (R.aroots K).toFinset, ∑ w ∈ (S.aroots K).toFinset, log ‖z-w‖ := by
  have hr : (R.leadingCoeff:K) ≠ 0 := Int.cast_ne_zero.mpr hR.lead.ne'
  have hs := nonzero K hR hS hne
  have he (z : K) (hz : z ∈ (R.aroots K).toFinset) :
      log ‖(S.leadingCoeff:K) * ∏ w ∈ (S.aroots K).toFinset, (z-w)‖ =
        log ‖(S.leadingCoeff:K)‖ + ∑ w ∈ (S.aroots K).toFinset, log ‖z-w‖ := by
    obtain ⟨ha,hb⟩ := mul_ne_zero_iff.mp (hs z hz)
    rw [norm_mul,log_mul (norm_ne_zero_iff.mpr ha) (norm_ne_zero_iff.mpr hb),
      log_prod K _ (Finset.prod_ne_zero_iff.mp hb)]
  rw [resultant_prod K hR hS,norm_mul,log_mul (norm_ne_zero_iff.mpr (pow_ne_zero _ hr))
    (norm_ne_zero_iff.mpr (Finset.prod_ne_zero_iff.mpr hs)),norm_pow,log_pow,
    log_prod K _ hs,Finset.sum_congr rfl he,Finset.sum_add_distrib,Finset.sum_const,
    nsmul_eq_mul,LocalDiscr.card K hR,add_assoc]

end Algebra

theorem exact_cost (K : Type*) [NormedField K] [CharZero K] [IsUltrametricDist K]
    [IsAlgClosed K] (hR : Factor R) (hS : Factor S) (hne : R ≠ S) :
    (∑ z ∈ (R.aroots K).toFinset, ∑ w ∈ (S.aroots K).toFinset, kernel z w) =
      -log ‖((Polynomial.resultant R S R.natDegree S.natDegree:ℤ):K)‖ := by
  have he : (∑ z ∈ (R.aroots K).toFinset, ∑ w ∈ (S.aroots K).toFinset, kernel z w) =
      ∑ z ∈ (R.aroots K).toFinset, ∑ w ∈ (S.aroots K).toFinset,
        (log (m z) + log (m w) - log ‖z-w‖) := by
    refine Finset.sum_congr rfl fun z hz => Finset.sum_congr rfl fun w hw => ?_
    rw [kernel,if_neg (separate K hR hS hne z hz w hw)]
  have hr : (∑ z ∈ (R.aroots K).toFinset, log (m z)) = -log ‖(R.leadingCoeff:K)‖ :=
    eq_neg_of_add_eq_zero_right (LocalGauss.gauss K hR)
  have hs : (∑ w ∈ (S.aroots K).toFinset, log (m w)) = -log ‖(S.leadingCoeff:K)‖ :=
    eq_neg_of_add_eq_zero_right (LocalGauss.gauss K hS)
  rw [he,resultant_log K hR hS hne]
  simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,
    ← Finset.mul_sum,LocalDiscr.card K hR,LocalDiscr.card K hS,hr,hs]
  ring

theorem unit (K : Type*) [NormedField K] [CharZero K] [IsUltrametricDist K] [IsAlgClosed K]
    (hR : Factor R) (hS : Factor S) (hne : R ≠ S)
    (hu : |Polynomial.resultant R S R.natDegree S.natDegree| = 1) :
    ∀ z ∈ (R.aroots K).toFinset, ∀ w ∈ (S.aroots K).toFinset, chord z (some w) = 1 := by
  have he := exact_cost K hR hS hne
  have hh : ‖((Polynomial.resultant R S R.natDegree S.natDegree:ℤ):K)‖ = 1 := by
    rcases abs_eq (by norm_num : (0:ℤ) ≤ 1) |>.mp hu with h|h <;> simp [h]
  rw [hh,log_one,neg_zero] at he
  intro z hz w hw
  have hl := (log_bound (separate K hR hS hne z hz w hw)).trans
    ((Finset.single_le_sum (s:=(S.aroots K).toFinset) (fun a _ => kernel_nonneg z a) hw).trans
      (Finset.single_le_sum (s:=(R.aroots K).toFinset)
        (fun b _ => Finset.sum_nonneg (s:=(S.aroots K).toFinset) fun a _ => kernel_nonneg b a) hz))
  exact le_antisymm (LocalChord.le _ _) (sub_nonpos.mp (hl.trans_eq he))

def term (R S : P) (p : Nat.Primes) :=
  ∑ z ∈ LocalPlaces.roots R p, ∑ w ∈ LocalPlaces.roots S p, kernel z w

theorem product_formula (hR : Factor R) (hS : Factor S) (hne : R ≠ S) :
    HasSum (term R S) (log |((Polynomial.resultant R S R.natDegree S.natDegree:ℤ):ℝ)|) := by
  have he : term R S = (fun p : Nat.Primes =>
      -log ‖((Polynomial.resultant R S R.natDegree S.natDegree:ℤ):LocalPadic.K p)‖) :=
    funext fun p => exact_cost (LocalPadic.K p) hR hS hne
  rw [he]
  exact LocalPadic.product_formula _ (ChebPair.resultant_log hR hS hne).1


open ChebUnit SweepHeight SweepLimit

def normalized (R S : P) (p : Nat.Primes) :=
  term R S p / ((R.natDegree : ℝ)*S.natDegree)

lemma nn (R S : P) (p : Nat.Primes) : 0 ≤ normalized R S p :=
  div_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    kernel_nonneg _ _) (by positivity)

theorem total (hR : Factor R) (hS : Factor S) (hne : R ≠ S) :
    HasSum (normalized R S) (pairCost R S) := by
  have ht := (product_formula hR hS hne).div_const ((R.natDegree:ℝ)*S.natDegree)
  rw [(ChebPair.resultant hR hS hne).2] at ht
  exact ht

/-- The same upper bound includes a repeated orbit, in which case
the discriminant replaces the vanishing resultant. -/
theorem sum_bound (hR : Factor R) (hS : Factor S) :
    Summable (normalized R S) ∧ (∑' p, normalized R S p) ≤ pairCost R S := by
  by_cases he : R = S
  · subst S
    have hu : normalized R R = LocalPlaces.localTerm R := by
      funext p
      rw [normalized,LocalPlaces.localTerm,sq]
      rfl
    rw [hu]
    have hd := LocalPlaces.total hR
    rw [hd.tsum_eq]
    constructor
    · exact hd.summable
    unfold pairCost height LocalPlaces.disc
    linarith [(ChebPair.discr hR).2]
  exact ⟨(total hR hS he).summable,(total hR hS he).tsum_eq.le⟩

/-- Simultaneous mixed tests, allowing an independently chosen centre at
each prime. No diagonal subtraction is needed for distinct orbits. -/
theorem centers (hR : Factor R) (hS : Factor S) (hne : R ≠ S)
    (a : ∀ p : Nat.Primes, Option (LocalPadic.K p)) :
    Summable (fun p => LocalPlaces.avg R p (a p) * LocalPlaces.avg S p (a p)) ∧
    (∑' p, LocalPlaces.avg R p (a p) * LocalPlaces.avg S p (a p)) ≤ pairCost R S := by
  have hl (p : Nat.Primes) : LocalPlaces.avg R p (a p) * LocalPlaces.avg S p (a p) ≤
      normalized R S p := by
    rw [LocalPlaces.avg,LocalPlaces.avg,div_mul_div_comm,normalized]
    apply div_le_div_of_nonneg_right _ (by positivity)
    unfold LocalEnergy.mass term
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun z hz => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun w hw =>
      LocalChord.product (separate (LocalPadic.K p) hR hS hne z hz w hw) (a p)
  have hm (T : P) (p : Nat.Primes) : 0 ≤ LocalPlaces.avg T p (a p) :=
    div_nonneg (Finset.sum_nonneg fun _ _ => weight_nn _ _) (Nat.cast_nonneg _)
  have ht := total hR hS hne
  have hs := Summable.of_nonneg_of_le (fun p => mul_nonneg (hm R p) (hm S p)) hl ht.summable
  exact ⟨hs,(hs.tsum_le_tsum hl ht.summable).trans_eq ht.tsum_eq⟩

theorem finite {F : ℂ → ℂ} (hF : Differentiable ℂ F) :
    ∃ C A δ₀ : ℝ, 0 ≤ C ∧ 0 < A ∧ 0 < δ₀ ∧
    ∀ r : ℝ, 0 < r → r < 1 → ∀ R S : P, Factor R → Factor S →
    ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
    (score F R + RadialObjective.error C r R + (score F S + RadialObjective.error C r S))/2
      ≤ value F + δ →
    (∑' p, normalized R S p) + loss R * loss S / 8 ≤ 2 * (A / log (log (1/δ))) := by
  obtain ⟨C,A,δ₀,hC,hA,h₀,h⟩ := RadialRate.cross hF
  refine ⟨C,A,δ₀,hC,hA,h₀,?_⟩
  intro r hr hr1 R S hR hS δ hδ hs he
  exact (add_le_add (sum_bound hR hS).2 le_rfl).trans (h r hr hr1 R S hR hS δ hδ hs he)

theorem limit {F : ℂ → ℂ} (hF : Differentiable ℂ F) {R S : ℕ → P}
    (hr : ∀ n, Factor (R n)) (hir : Function.Injective R)
    (ht : Tendsto (fun n => score F (R n)) atTop (𝓝 (value F)))
    (hs : ∀ n, Factor (S n)) (his : Function.Injective S)
    (hu : Tendsto (fun n => score F (S n)) atTop (𝓝 (value F))) :
    Tendsto (fun n => ∑' p, normalized (R n) (S n) p) atTop (𝓝 0) := by
  obtain ⟨μ,J,hμ⟩ := attaining_probability hF
  have hb := SweepLimit.joint hF hμ hr hir ht hs his hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hb
    (fun n => tsum_nonneg fun p => nn _ _ p) ?_
  intro n
  exact (sum_bound (hr n) (hs n)).2.trans
    (le_add_of_nonneg_right (div_nonneg (mul_nonneg (loss_nonneg _) (loss_nonneg _)) (by norm_num)))

theorem centers_limit {F : ℂ → ℂ} (hF : Differentiable ℂ F) {R S : ℕ → P}
    (hr : ∀ n, Factor (R n)) (hir : Function.Injective R)
    (ht : Tendsto (fun n => score F (R n)) atTop (𝓝 (value F)))
    (hs : ∀ n, Factor (S n)) (his : Function.Injective S)
    (hu : Tendsto (fun n => score F (S n)) atTop (𝓝 (value F)))
    (hne : ∀ᶠ n in atTop, R n ≠ S n)
    (a : ℕ → ∀ p : Nat.Primes, Option (LocalPadic.K p)) :
    Tendsto (fun n => ∑' p, LocalPlaces.avg (R n) p (a n p) *
      LocalPlaces.avg (S n) p (a n p)) atTop (𝓝 0) := by
  obtain ⟨μ,J,hμ⟩ := attaining_probability hF
  have hb := SweepLimit.joint hF hμ hr hir ht hs his hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hb ?_ ?_
  · exact Eventually.of_forall fun n => tsum_nonneg fun p =>
      mul_nonneg (LocalPlaces.uniform (hr n) p _).1 (LocalPlaces.uniform (hs n) p _).1
  filter_upwards [hne] with n hn
  exact (centers (hr n) (hs n) hn (a n)).2.trans
    (le_add_of_nonneg_right (div_nonneg (mul_nonneg (loss_nonneg _) (loss_nonneg _)) (by norm_num)))

#print axioms centers_limit
#print axioms exact_cost
#print axioms unit
#print axioms product_formula
#print axioms total
#print axioms sum_bound
#print axioms centers
#print axioms LocalResultant.finite
#print axioms LocalResultant.limit
end LocalResultant
