import TraceAlgebraic
import TraceConsequences
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-!
Empirical distributions of the real conjugates of a monic irreducible
integer polynomial with nonnegative real roots. The log test of the
polynomial itself is deliberately excluded. Every fixed test is valid
eventually in an injective sequence of target polynomials.
-/
noncomputable section
open MeasureTheory Filter Polynomial TraceRoots TraceExceptions
open scoped Classical ENNReal
namespace TraceEmpirical

def counting (s : Multiset ℂ) : Measure ℝ :=
  (s.map (fun z => Measure.dirac z.re)).sum

lemma counting_mass (s : Multiset ℂ) :
    counting s Set.univ = (s.card : ℝ≥0∞) := by
  induction s using Multiset.induction_on with
  | empty => simp [counting]
  | cons z s ih =>
    rw [show counting (z ::ₘ s) = Measure.dirac z.re + counting s by simp [counting],
      Measure.add_apply,ih]
    simp [add_comm]

lemma counting_int (s : Multiset ℂ) (f : ℝ → ℝ) : Integrable f (counting s) := by
  induction s using Multiset.induction_on with
  | empty => simp [counting]
  | cons z s ih =>
    rw [show counting (z ::ₘ s) = Measure.dirac z.re + counting s by simp [counting]]
    exact (integrable_dirac (by finiteness)).add_measure ih

lemma counting_integral (s : Multiset ℂ) (f : ℝ → ℝ) :
    (∫ x : ℝ, f x ∂counting s) = (s.map (fun z => f z.re)).sum := by
  induction s using Multiset.induction_on with
  | empty => simp [counting]
  | cons z s ih =>
    rw [show counting (z ::ₘ s) = Measure.dirac z.re + counting s by simp [counting],
      integral_add_measure (integrable_dirac (by finiteness)) (counting_int s f),
      integral_dirac,ih]
    simp

lemma counting_ae (s : Multiset ℂ) {Q : ℝ → Prop} (h : ∀ z ∈ s, Q z.re) :
    ∀ᵐ x : ℝ ∂counting s, Q x := by
  induction s using Multiset.induction_on with
  | empty => simp [counting]
  | cons z s ih =>
    rw [show counting (z ::ₘ s) = Measure.dirac z.re + counting s by simp [counting],
      ae_add_measure_iff,ae_dirac_eq]
    exact ⟨h z (Multiset.mem_cons_self _ _),ih (fun w hw => h w (Multiset.mem_cons_of_mem hw))⟩

/-- The normalized distribution of the roots, counted with multiplicity. -/
def law (R : P) (hR : Target R) : ProbabilityMeasure ℝ :=
  ⟨(R.natDegree : ℝ≥0∞)⁻¹ • counting (R.aroots ℂ),by
    constructor
    rw [Measure.smul_apply,smul_eq_mul,counting_mass,roots_card]
    exact ENNReal.inv_mul_cancel (by exact_mod_cast hR.pos.ne') (by finiteness)⟩

variable {R p : P}

theorem law_integrable (hR : Target R) (f : ℝ → ℝ) :
    Integrable f (law R hR : Measure ℝ) := by
  have hp : (R.natDegree:ℝ≥0∞) ≠ 0 := by exact_mod_cast hR.pos.ne'
  exact (counting_int (R.aroots ℂ) f).smul_measure (ENNReal.inv_ne_top.mpr hp)

theorem law_integral (hR : Target R) (f : ℝ → ℝ) :
    (∫ x : ℝ, f x ∂(law R hR : Measure ℝ)) =
      ((R.aroots ℂ).map (fun z => f z.re)).sum / R.natDegree := by
  rw [law,ProbabilityMeasure.coe_mk,integral_smul_measure,ENNReal.toReal_inv,
    ENNReal.toReal_natCast,counting_integral,smul_eq_mul,div_eq_mul_inv,mul_comm]

theorem law_ae (hR : Target R) {Q : ℝ → Prop} (h : ∀ z ∈ R.aroots ℂ, Q z.re) :
    ∀ᵐ x : ℝ ∂(law R hR : Measure ℝ), Q x := by
  have hh := ae_iff.mp (counting_ae (R.aroots ℂ) h)
  rw [ae_iff,law,ProbabilityMeasure.coe_mk,Measure.smul_apply,hh,smul_zero]

theorem mean_eq (hR : Target R) :
    TraceRate.mean (law R hR : Measure ℝ) = TraceExceptions.mean R :=
  law_integral hR (fun x => x)

theorem ae_nonneg (hR : Target R) :
    ∀ᵐ x : ℝ ∂(law R hR : Measure ℝ), 0 ≤ x :=
  law_ae hR (fun z hz => (hR.real z hz).2)

theorem first (hR : Target R) :
    Integrable (fun x : ℝ => x) (law R hR : Measure ℝ) :=
  law_integrable hR _

theorem test (hR : Target R) (_hp : p ≠ 0) (hnd : ¬R ∣ p) :
    Integrable (fun x : ℝ => Real.log ‖aeval (x:ℂ) p‖) (law R hR : Measure ℝ) ∧
    0 ≤ (∫ x : ℝ, Real.log ‖aeval (x:ℂ) p‖ ∂(law R hR : Measure ℝ)) ∧
    ∀ᵐ x : ℝ ∂(law R hR : Measure ℝ), aeval (x:ℂ) p ≠ 0 := by
  have hn : ∀ z ∈ R.aroots ℂ, aeval z p ≠ 0 :=
    fun z hz he => hnd (TraceExceptions.divides hR hz he)
  refine ⟨law_integrable hR _,?_,law_ae hR ?_⟩
  · rw [law_integral]
    have he : (R.aroots ℂ).map (fun z => Real.log ‖aeval (z.re:ℂ) p‖) =
        (R.aroots ℂ).map (fun z => Real.log ‖aeval z p‖) := by
      refine Multiset.map_congr rfl fun z hz => ?_
      rw [← (hR.real z hz).1]
    rw [he]
    exact div_nonneg (TraceExceptions.log_nonneg hR _ hn) (by positivity)
  intro z hz
  rw [← (hR.real z hz).1]
  exact hn z hz

theorem finite_target_divisors (hp : p ≠ 0) :
    {R : P | Target R ∧ R ∣ p}.Finite := by
  refine ((p.aroots ℂ).toFinset.finite_toSet.image (minpoly ℤ)).subset ?_
  rintro R ⟨hR,hdiv⟩
  obtain ⟨z,hz⟩ := Multiset.card_pos_iff_exists_mem.mp
    (show 0 < (R.aroots ℂ).card by rw [roots_card]; exact hR.pos)
  have he := (mem_aroots.mp hz).2
  have hi : IsIntegral ℤ z := ⟨R,hR.monic,he⟩
  have hm : minpoly ℤ z = R := eq_of_monic_of_associated (minpoly.monic hi) hR.monic
    ((minpoly.irreducible hi).associated_of_dvd hR.irred (minpoly.isIntegrallyClosed_dvd hi he))
  refine ⟨z,?_,hm⟩
  apply Multiset.mem_toFinset.mpr
  apply mem_aroots.mpr
  obtain ⟨q,rfl⟩ := hdiv
  exact ⟨hp,by rw [map_mul,he,zero_mul]⟩

theorem eventually_not_dvd {R : ℕ → P} (hR : ∀ n, Target (R n))
    (hinj : Function.Injective R) (hp : p ≠ 0) : ∀ᶠ n in atTop, ¬R n ∣ p := by
  obtain ⟨N,hN⟩ := ((finite_target_divisors hp).preimage hinj.injOn).bddAbove
  filter_upwards [eventually_gt_atTop N] with n hn
  exact fun h => hn.not_ge (hN (show n ∈ R ⁻¹' {r : P | Target r ∧ r ∣ p} from ⟨hR n,h⟩))

theorem eventual_test {R : ℕ → P} (hR : ∀ n, Target (R n))
    (hinj : Function.Injective R) (hp : p ≠ 0) :
    ∀ᶠ n in atTop,
      Integrable (fun x : ℝ => Real.log ‖aeval (x:ℂ) p‖) (law (R n) (hR n) : Measure ℝ) ∧
      0 ≤ (∫ x : ℝ, Real.log ‖aeval (x:ℂ) p‖ ∂(law (R n) (hR n) : Measure ℝ)) ∧
      ∀ᵐ x : ℝ ∂(law (R n) (hR n) : Measure ℝ), aeval (x:ℂ) p ≠ 0 :=
  (eventually_not_dvd hR hinj hp).mono (fun n hn => test (hR n) hp hn)

#print axioms law
#print axioms law_integral
#print axioms mean_eq
#print axioms ae_nonneg
#print axioms first
#print axioms test
#print axioms finite_target_divisors
#print axioms eventually_not_dvd
#print axioms eventual_test
end TraceEmpirical
end
