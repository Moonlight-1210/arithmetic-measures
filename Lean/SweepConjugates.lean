import SweepTransport
import SweepHeight
import SweepMix

/-!
Transfer from finite mixtures of interval sweeps to the unmodified
probabilities on complex roots. Neither compact support in the plane nor
a moment condition on the empirical probabilities is assumed.
-/
noncomputable section
open MeasureTheory Filter TraceRoots TraceNormalize SweepDisk SweepBase SweepHeight
open scoped Classical Topology ENNReal
namespace SweepConjugates

def orbit (R : P) (hR : Factor R) : ProbabilityMeasure ℂ :=
  ⟨(R.natDegree : ℝ≥0∞)⁻¹ • ∑ z ∈ rootsOf R, Measure.dirac z, by
    constructor
    rw [Measure.smul_apply,smul_eq_mul]
    simp only [Measure.finsetSum_apply,measure_univ,Finset.sum_const,nsmul_eq_mul,mul_one,
      count_roots hR.simple]
    exact ENNReal.inv_mul_cancel (by exact_mod_cast hR.degree.ne') (by finiteness)⟩

def lift (μ : ProbabilityMeasure ℝ) : ProbabilityMeasure ℂ :=
  μ.map Complex.continuous_ofReal.measurable.aemeasurable

lemma lift_cont : Continuous lift :=
  ProbabilityMeasure.continuous_map Complex.continuous_ofReal

lemma lift_integral (μ : ProbabilityMeasure ℝ) (f : BoundedContinuousFunction ℂ ℝ) :
    (∫ z, f z ∂(lift μ : Measure ℂ)) = ∫ x : ℝ, f (x:ℂ) ∂(μ : Measure ℝ) := by
  rw [lift,ProbabilityMeasure.toMeasure_map,
    integral_map Complex.continuous_ofReal.measurable.aemeasurable
      f.continuous.aestronglyMeasurable]

variable {R : P}

theorem orbit_integral (hR : Factor R) (f : ℂ → ℝ) :
    (∫ z, f z ∂(orbit R hR : Measure ℂ)) = (∑ z ∈ rootsOf R, f z) / R.natDegree := by
  have hi (z : ℂ) (_ : z ∈ rootsOf R) : Integrable f (Measure.dirac z) :=
    integrable_dirac (by finiteness)
  rw [orbit,ProbabilityMeasure.coe_mk,integral_smul_measure,integral_finsetSum_measure hi,
    ENNReal.toReal_inv,ENNReal.toReal_natCast,smul_eq_mul,div_eq_inv_mul]
  simp only [integral_dirac]

theorem integral (hR : Factor R) (f : BoundedContinuousFunction ℂ ℝ) :
    (∫ z, f z ∂(orbit R hR : Measure ℂ)) =
      ((R.aroots ℂ).map (fun z => f z)).sum / R.natDegree := by
  rw [orbit_integral, sum_roots hR.simple]

def swept (R : P) (hR : Factor R) : ProbabilityMeasure ℝ :=
  ⟨SweepMix.mix R β,SweepMix.probability hR probability⟩

theorem compare (f : BoundedContinuousFunction ℂ ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (R : P) (hR : Factor R),
      |(∫ z, f z ∂(orbit R hR : Measure ℂ)) -
        (∫ z, f z ∂(lift (swept R hR) : Measure ℂ))| ≤ ε + C * loss R := by
  obtain ⟨C,hC,h⟩ := SweepTransport.test f hε
  refine ⟨C,hC,?_⟩
  intro R hR
  have hi (z : ℂ) (_ : z ∈ rootsOf R) : Integrable (fun x : ℝ => f (x:ℂ)) (β z) :=
    SweepMix.cont_int (SweepDisk.support z) (f.continuous.comp Complex.continuous_ofReal)
  have hd := Nat.cast_pos (α:=ℝ) |>.mpr hR.degree
  rw [orbit_integral,lift_integral,swept,ProbabilityMeasure.coe_mk,
    SweepMix.integral hR hi,← sub_div,← Finset.sum_sub_distrib,abs_div,abs_of_pos hd]
  have hh := Finset.sum_le_sum (s:=rootsOf R) fun z _ => h z
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, count_roots hR.simple,
    ← Finset.mul_sum] at hh
  apply (div_le_div_of_nonneg_right ((Finset.abs_sum_le_sum_abs _ _).trans hh) hd.le).trans
  rw [loss,add_div,mul_div_cancel_left₀ _ hd.ne',mul_div_assoc]

theorem transfer {R : ℕ → P} {μ : ProbabilityMeasure ℝ} (hr : ∀ n, Factor (R n))
    (hd : Tendsto (fun n => loss (R n)) atTop (𝓝 0))
    (hw : Tendsto (β:=ProbabilityMeasure ℝ) (fun n => (⟨SweepMix.mix (R n) β,SweepMix.probability (hr n) probability⟩ :
      ProbabilityMeasure ℝ)) atTop (𝓝 μ)) :
    Tendsto (fun n => orbit (R n) (hr n)) atTop (𝓝 (lift μ)) := by
  have hm : Tendsto (fun n => lift (swept (R n) (hr n))) atTop (𝓝 (lift μ)) :=
    (lift_cont.tendsto μ).comp hw
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro f
  have ht := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hm f
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have he : 0 < ε/3 := by positivity
  obtain ⟨C,_,hc⟩ := compare f he
  have h₀ : Tendsto (fun n => C * loss (R n)) atTop (𝓝 0) := by
    simpa only [mul_zero] using hd.const_mul C
  filter_upwards [Metric.tendsto_nhds.mp ht _ he,h₀.eventually (gt_mem_nhds he)] with n hn hk
  have h₁ : dist (∫ z, f z ∂(orbit (R n) (hr n) : Measure ℂ))
      (∫ z, f z ∂(lift (swept (R n) (hr n)) : Measure ℂ)) ≤ ε/3 + C * loss (R n) := by
    rw [Real.dist_eq]
    exact hc (R n) (hr n)
  apply (dist_triangle _ _ _).trans_lt
    ((add_lt_add_of_le_of_lt h₁ hn).trans_le ?_)
  linarith

#print axioms orbit_integral
#print axioms SweepConjugates.integral
#print axioms SweepConjugates.compare
#print axioms transfer
end SweepConjugates
