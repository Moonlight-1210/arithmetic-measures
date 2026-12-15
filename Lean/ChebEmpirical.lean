import TraceEmpirical
import TraceNormalize

/-!
The empirical conjugate measure for a nonconstant irreducible integer
polynomial with positive leading coefficient. For an injective family
of polynomials supported on [0,1], any fixed integer polynomial test
eventually holds, with the exact normalized leading-coefficient loss.
-/
noncomputable section
open MeasureTheory Filter Real Polynomial TraceRoots TraceNormalize
open scoped Classical ENNReal
namespace ChebEmpirical

/-- The normalized counting law of the real parts, with multiplicity. -/
def law (R : P) (hR : Factor R) : ProbabilityMeasure ℝ :=
  ⟨(R.natDegree : ℝ≥0∞)⁻¹ • TraceEmpirical.counting (R.aroots ℂ), by
    constructor
    rw [Measure.smul_apply,smul_eq_mul,TraceEmpirical.counting_mass,TraceExceptions.roots_card]
    exact ENNReal.inv_mul_cancel (by exact_mod_cast hR.degree.ne') (by finiteness)⟩

variable {R p : P}

theorem law_integrable (hR : Factor R) (f : ℝ → ℝ) :
    Integrable f (law R hR : Measure ℝ) := by
  have hp : (R.natDegree:ℝ≥0∞) ≠ 0 := by exact_mod_cast hR.degree.ne'
  exact (TraceEmpirical.counting_int (R.aroots ℂ) f).smul_measure (ENNReal.inv_ne_top.mpr hp)

theorem law_integral (hR : Factor R) (f : ℝ → ℝ) :
    (∫ x : ℝ, f x ∂(law R hR : Measure ℝ)) =
      ((R.aroots ℂ).map (fun z => f z.re)).sum / R.natDegree := by
  rw [law,ProbabilityMeasure.coe_mk,integral_smul_measure,ENNReal.toReal_inv,
    ENNReal.toReal_natCast,TraceEmpirical.counting_integral,smul_eq_mul,div_eq_mul_inv,mul_comm]

theorem law_ae (hR : Factor R) {Q : ℝ → Prop} (h : ∀ z ∈ R.aroots ℂ, Q z.re) :
    ∀ᵐ x : ℝ ∂(law R hR : Measure ℝ), Q x := by
  have hh := ae_iff.mp (TraceEmpirical.counting_ae (R.aroots ℂ) h)
  rw [ae_iff,law,ProbabilityMeasure.coe_mk,Measure.smul_apply,hh,smul_zero]

theorem support (hR : Factor R)
    (hall : ∀ z ∈ R.aroots ℂ, z = (z.re:ℂ) ∧ z.re ∈ Set.Icc (0:ℝ) 1) :
    (law R hR : Measure ℝ).support ⊆ Set.Icc (0:ℝ) 1 :=
  Measure.support_subset_of_isClosed isClosed_Icc (law_ae hR (fun z hz => (hall z hz).2))

/-- The resultant inequality at the true roots, with no smoothing loss. -/
theorem test (hR : Factor R)
    (hall : ∀ z ∈ R.aroots ℂ, z = (z.re:ℂ) ∧ z.re ∈ Set.Icc (0:ℝ) 1)
    (hnd : ¬R ∣ p) :
    Integrable (fun x : ℝ => log ‖aeval (x:ℂ) p‖) (law R hR : Measure ℝ) ∧
    -(logLead R / R.natDegree) * p.natDegree ≤
      (∫ x : ℝ, log ‖aeval (x:ℂ) p‖ ∂(law R hR : Measure ℝ)) ∧
    ∀ᵐ x : ℝ ∂(law R hR : Measure ℝ), aeval (x:ℂ) p ≠ 0 := by
  have hn (z : ℂ) (hz : z ∈ R.aroots ℂ) : aeval z p ≠ 0 :=
    fun he => hnd (hR.divides (z:=z) (mem_aroots.mp hz).2 he)
  refine ⟨law_integrable hR _, ?_, law_ae hR ?_⟩
  · rw [law_integral]
    have he : (R.aroots ℂ).map (fun z => log ‖aeval (z.re:ℂ) p‖) =
        (R.aroots ℂ).map (fun z => log ‖aeval z p‖) := by
      refine Multiset.map_congr rfl fun z hz => ?_
      rw [← (hall z hz).1]
    have hr := resultant_bound R p p.natDegree le_rfl hR.irred.ne_zero hR.simple
      (fun z hz => hn z (by simpa [rootsOf] using hz))
    rw [sum_roots hR.simple] at hr
    rw [he]
    have hd : 0 < (R.natDegree:ℝ) := Nat.cast_pos.mpr hR.degree
    field_simp
    linarith
  intro z hz
  rw [← (hall z hz).1]
  exact hn z hz

/-- A nonzero polynomial has only finitely many distinct normalized divisors.
A shared root identifies a factor without requiring it to be monic. -/
theorem finite_factor_divisors (hp : p ≠ 0) :
    {R : P | Factor R ∧ R ∣ p}.Finite := by
  obtain ⟨B, c, _, hB⟩ := decompose hp (show (0:ℝ) < 1 by exact zero_lt_one)
  refine B.s.finite_toSet.subset ?_
  rintro R ⟨hR, hdiv⟩
  obtain ⟨z,hz⟩ := Multiset.card_pos_iff_exists_mem.mp
    (show 0 < (R.aroots ℂ).card by rw [TraceExceptions.roots_card]; exact hR.degree)
  have he := (mem_aroots.mp hz).2
  have hz' : aeval z p = 0 := by
    obtain ⟨q,rfl⟩ := hdiv
    rw [map_mul, he, zero_mul]
  have hr : ¬TraceMajorant.regular B.s z := fun hh => (hB z).1.mp hh hz'
  unfold TraceMajorant.regular at hr
  push Not at hr
  obtain ⟨q, hq, hqz⟩ := hr
  have heq : R = q := hR.eq_of_dvd (B.factor q hq) (hR.divides he hqz)
  exact heq.symm ▸ hq

theorem eventually_not_dvd {R : ℕ → P} (hR : ∀ n, Factor (R n))
    (hinj : Function.Injective R) (hp : p ≠ 0) : ∀ᶠ n in atTop, ¬R n ∣ p := by
  obtain ⟨N,hN⟩ := ((finite_factor_divisors hp).preimage hinj.injOn).bddAbove
  filter_upwards [eventually_gt_atTop N] with n hn
  exact fun h => hn.not_ge (hN (show n ∈ R ⁻¹' {r : P | Factor r ∧ r ∣ p} from ⟨hR n,h⟩))

theorem eventual_test {R : ℕ → P} (hR : ∀ n, Factor (R n))
    (hall : ∀ n, ∀ z ∈ (R n).aroots ℂ, z = (z.re:ℂ) ∧ z.re ∈ Set.Icc (0:ℝ) 1)
    (hinj : Function.Injective R) (hp : p ≠ 0) :
    ∀ᶠ n in atTop,
      Integrable (fun x : ℝ => log ‖aeval (x:ℂ) p‖) (law (R n) (hR n) : Measure ℝ) ∧
      -(logLead (R n) / (R n).natDegree) * p.natDegree ≤
        (∫ x : ℝ, log ‖aeval (x:ℂ) p‖ ∂(law (R n) (hR n) : Measure ℝ)) ∧
      ∀ᵐ x : ℝ ∂(law (R n) (hR n) : Measure ℝ), aeval (x:ℂ) p ≠ 0 :=
  (eventually_not_dvd hR hinj hp).mono (fun n hn => test (hR n) (hall n) hn)

/-- Form compatible with the sequential compactness argument. -/
theorem tests {R : ℕ → P} (hR : ∀ n, Factor (R n))
    (hall : ∀ n, ∀ z ∈ (R n).aroots ℂ, z = (z.re:ℂ) ∧ z.re ∈ Set.Icc (0:ℝ) 1)
    (hinj : Function.Injective R) (p : P) (hp : p ≠ 0) :
    ∀ᶠ n in atTop,
      (∀ᵐ x : ℝ ∂(law (R n) (hR n) : Measure ℝ), aeval (x:ℂ) p ≠ 0) ∧
      Integrable (fun x : ℝ => log ‖aeval (x:ℂ) p‖) (law (R n) (hR n) : Measure ℝ) ∧
      -(logLead (R n) / (R n).natDegree) * p.natDegree ≤
        ∫ x : ℝ, log ‖aeval (x:ℂ) p‖ ∂(law (R n) (hR n) : Measure ℝ) :=
  (eventual_test hR hall hinj hp).mono (fun _ h => ⟨h.2.2, h.1, h.2.1⟩)

#print axioms ChebEmpirical.law_integral
#print axioms ChebEmpirical.support
#print axioms ChebEmpirical.finite_factor_divisors
#print axioms ChebEmpirical.eventual_test
#print axioms ChebEmpirical.tests
end ChebEmpirical

