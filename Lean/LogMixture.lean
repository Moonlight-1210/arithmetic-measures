import LogKernel

/-! Bilinear calculus for finite mixtures of measures of finite log energy. -/
noncomputable section
open MeasureTheory Real Finset
open scoped Classical
namespace LogMixture
open LogKernel
variable {ι : Type*}
def mix (s : Finset ι) (w : ι → ℝ) (f : ι → Measure ℂ) : Measure ℂ :=
  ∑ i ∈ s, (ENNReal.ofReal (w i)) • f i

variable {s : Finset ι} {w : ι → ℝ} {f : ι → Measure ℂ} {ν : Measure ℂ}

lemma mass (hw : ∀ i ∈ s, 0 ≤ w i) (hf : ∀ i ∈ s, IsFiniteMeasure (f i)) :
    (mix s w f).real Set.univ = ∑ i ∈ s, w i * (f i).real Set.univ := by
  rw [measureReal_def,mix,Measure.finsetSum_apply,ENNReal.toReal_sum]
  · apply sum_congr rfl
    intro i hi
    rw [Measure.smul_apply,smul_eq_mul,ENNReal.toReal_mul,ENNReal.toReal_ofReal (hw i hi)]
    rfl
  · intro i hi
    have := hf i hi
    rw [Measure.smul_apply,smul_eq_mul]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)

lemma finite (w : ι → ℝ) (hf : ∀ i ∈ s, IsFiniteMeasure (f i)) :
    IsFiniteMeasure (mix s w f) := by
  constructor
  rw [mix, Measure.finsetSum_apply]
  apply ENNReal.sum_lt_top.mpr
  intro i hi
  have := hf i hi
  rw [Measure.smul_apply,smul_eq_mul]
  exact lt_top_iff_ne_top.mpr (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))

lemma diffuse (w : ι → ℝ) (hf : ∀ i ∈ s, NullSingletonClass (f i)) :
    NullSingletonClass (mix s w f) := by
  constructor
  intro x
  rw [mix, Measure.finsetSum_apply]
  apply sum_eq_zero
  intro i hi
  have := hf i hi
  rw [Measure.smul_apply,measure_singleton,smul_zero]

lemma integrable (w : ι → ℝ) {g : ℂ → ℝ} (h : ∀ i ∈ s, Integrable g (f i)) :
    Integrable g (mix s w f) :=
  integrable_finsetSum_measure.mpr fun i hi => (h i hi).smul_measure ENNReal.ofReal_ne_top

variable [IsFiniteMeasure ν]

lemma prod (w : ι → ℝ) (hf : ∀ i ∈ s, IsFiniteMeasure (f i)) :
    ν.prod (mix s w f) = ∑ i ∈ s, ENNReal.ofReal (w i) • ν.prod (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [mix]
  | @insert i s hi ih =>
    have := hf i (mem_insert_self i s)
    have hh (j : ι) (hj : j ∈ s) := hf j (mem_insert_of_mem hj)
    have := finite w hh
    have : IsFiniteMeasure (ENNReal.ofReal (w i) • f i) := by
      constructor
      rw [Measure.smul_apply,smul_eq_mul]
      exact lt_top_iff_ne_top.mpr (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))
    have he : mix (insert i s) w f = ENNReal.ofReal (w i) • f i + mix s w f := by
      simp [mix,hi]
    rw [he,Measure.prod_add,Measure.prod_smul_right,ih hh,sum_insert hi]

lemma right (hw : ∀ i ∈ s, 0 ≤ w i) (hf : ∀ i ∈ s, IsFiniteMeasure (f i))
    (hg : ∀ i ∈ s, good ν (f i)) :
    good ν (mix s w f) ∧ energy ν (mix s w f) = ∑ i ∈ s, w i * energy ν (f i) := by
  unfold good energy
  rw [prod w hf]
  have hi (i : ι) (h : i ∈ s) := (show Integrable
    (fun p : ℂ × ℂ => log ‖p.1 - p.2‖) (ν.prod (f i)) from hg i h).smul_measure
      (ENNReal.ofReal_ne_top (r:=w i))
  refine ⟨integrable_finsetSum_measure.mpr hi,?_⟩
  rw [integral_finsetSum_measure hi]
  apply sum_congr rfl
  intro i h
  rw [integral_smul_measure, ENNReal.toReal_ofReal (hw i h),smul_eq_mul]

lemma exchange {μ : Measure ℂ} [IsFiniteMeasure μ] (h : good μ ν) :
    good ν μ ∧ energy ν μ = energy μ ν := by
  let L (p : ℂ × ℂ) := log ‖p.1-p.2‖
  have he : L ∘ Prod.swap = L := by
    ext p
    exact congrArg Real.log (norm_sub_rev _ _)
  have hm : Measurable L := by unfold L; fun_prop
  unfold good energy at *
  rw [← Measure.prod_swap (μ:=μ) (ν:=ν)]
  change Integrable L _ ∧ (∫ z, L z ∂_) = ∫ z, L z ∂_
  rw [integrable_map_measure hm.aestronglyMeasurable measurable_swap.aemeasurable,he,
    integral_map measurable_swap.aemeasurable hm.aestronglyMeasurable]
  exact ⟨h,integral_congr_ae (Filter.Eventually.of_forall (fun z => congrFun he z))⟩

lemma left (hw : ∀ i ∈ s, 0 ≤ w i) (hf : ∀ i ∈ s, IsFiniteMeasure (f i))
    (hg : ∀ i ∈ s, good (f i) ν) :
    good (mix s w f) ν ∧ energy (mix s w f) ν = ∑ i ∈ s, w i * energy (f i) ν := by
  have := finite w hf
  have hx (i : ι) (h : i ∈ s) := by
    have := hf i h
    exact exchange (hg i h)
  have ha := right hw hf (fun i h => (hx i h).1)
  have hb := exchange ha.1
  refine ⟨hb.1,hb.2.trans (ha.2.trans ?_)⟩
  exact sum_congr rfl (fun i h => congrArg (w i * ·) (hx i h).2)

#print axioms right
#print axioms left
end LogMixture
