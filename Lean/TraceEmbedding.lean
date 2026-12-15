import TraceCircleMeasure

/-!
Real measures pushed to the complex plane. The final identity writes the
mixed logarithmic energy with a sum of circles as an integral on the real line.
-/
noncomputable section
open MeasureTheory Real Filter TraceRoots
open scoped Classical
namespace TraceEmbedding

def emb (μ : Measure ℝ) := μ.map Complex.ofReal

def energy (μ : Measure ℝ) := ∫ u : ℝ×ℝ, log |u.1-u.2| ∂μ.prod μ

lemma emb_injective : Function.Injective emb :=
  (Complex.continuous_ofReal.measurableEmbedding Complex.ofReal_injective).map_injective

instance (μ : Measure ℝ) [IsProbabilityMeasure μ] : IsProbabilityMeasure (emb μ) :=
  Measure.isProbabilityMeasure_map Complex.measurable_ofReal.aemeasurable

instance (μ : Measure ℝ) [NullSingletonClass μ] : NullSingletonClass (emb μ) := by
  constructor
  intro z
  rw [emb,Measure.map_apply Complex.measurable_ofReal (measurableSet_singleton _)]
  exact ((Set.finite_singleton z).preimage Complex.ofReal_injective.injOn).measure_zero μ

variable {μ : Measure ℝ}

lemma first_int (hm : TraceSupport.Arithmetic μ) :
    Integrable (fun x => ‖x‖) (emb μ) := by
  rw [emb,integrable_map_measure continuous_norm.measurable.aestronglyMeasurable
    Complex.measurable_ofReal.aemeasurable]
  simp only [Function.comp_def,Complex.norm_real]
  exact hm.first.norm

lemma tail_int (hm : TraceSupport.Arithmetic μ) :
    Integrable (fun x => log (LogKernel.d x)) (emb μ) := by
  have hh : Measurable (fun x => log (LogKernel.d x)) := by unfold LogKernel.d; fun_prop
  refine ((first_int hm).const_mul 2).mono' hh.aestronglyMeasurable ?_
  refine Eventually.of_forall fun x => ?_
  have hu : 1 ≤ LogKernel.d x := le_add_of_nonneg_right (sq_nonneg _)
  have h₁ : LogKernel.d x ≤ (1+‖x‖)^2 := by unfold LogKernel.d; linarith [norm_nonneg x]
  have h₂ := Real.log_le_log (LogKernel.dp x) h₁
  rw [Real.log_pow] at h₂
  push_cast at h₂
  rw [Real.norm_eq_abs,abs_of_nonneg (Real.log_nonneg hu)]
  linarith [Real.log_le_sub_one_of_pos (show 0 < 1+‖x‖ by positivity)]

lemma emb_good [IsProbabilityMeasure μ] (hi : TraceGood.finiteLog μ) :
    LogKernel.good (emb μ) (emb μ) := by
  have hf : Measurable (fun u : ℂ × ℂ => log ‖u.1-u.2‖) := by fun_prop
  have hm := Complex.measurable_ofReal
  rw [LogKernel.good,emb,Measure.map_prod_map μ μ hm hm,
    integrable_map_measure hf.aestronglyMeasurable (hm.prodMap hm).aemeasurable]
  change Integrable (fun u : ℝ×ℝ => log ‖(u.1:ℂ)-(u.2:ℂ)‖) (μ.prod μ)
  simp only [← Complex.ofReal_sub,Complex.norm_real,
    Real.norm_eq_abs]
  exact hi

lemma emb_energy (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    LogKernel.energy (emb μ) (emb μ) = energy μ := by
  have hf : Measurable (fun u : ℂ × ℂ => log ‖u.1-u.2‖) := by fun_prop
  have hm := Complex.measurable_ofReal
  rw [LogKernel.energy,emb,Measure.map_prod_map μ μ hm hm,
    integral_map (hm.prodMap hm).aemeasurable hf.aestronglyMeasurable]
  change (∫ u : ℝ×ℝ, log ‖(u.1:ℂ)-(u.2:ℂ)‖ ∂μ.prod μ) = _
  simp only [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  rfl

variable [IsProbabilityMeasure μ]

lemma circle_int (hm : TraceSupport.Arithmetic μ) (z : ℂ) {r : ℝ} (hr : 0 < r) :
    Integrable (fun x : ℝ => log (max r ‖(x:ℂ)-z‖)) μ := by
  have hg := TraceCircleMeasure.mixed_good (emb μ) (first_int hm) z hr
  unfold LogKernel.good at hg
  have hj := hg.integral_prod_left
  have hf : Integrable (fun u : ℂ => log (max r ‖u-z‖)) (emb μ) :=
    hj.congr (Eventually.of_forall (fun u => TraceCircleMeasure.potential u z hr))
  have hh : Measurable (fun u : ℂ => log (max r ‖u-z‖)) := by fun_prop
  rw [emb,integrable_map_measure hh.aestronglyMeasurable
    Complex.measurable_ofReal.aemeasurable] at hf
  exact hf

lemma mixed_sum (hm : TraceSupport.Arithmetic μ) (p : P) {y : ℝ} (hy : 0 < y) :
    (∑ z ∈ rootsOf p, LogKernel.energy (emb μ) (TraceCircleMeasure.ω z (y^2))) =
      TraceBridge.average μ p y - logLead p := by
  let f (z : ℂ) (x : ℝ) := log (max (y^2) ‖(x:ℂ)-z‖)
  have hr : 0 < y^2 := by positivity
  have hf (z : ℂ) (_ : z ∈ rootsOf p) : Integrable (f z) μ := circle_int hm z hr
  have he (z : ℂ) : LogKernel.energy (emb μ) (TraceCircleMeasure.ω z (y^2)) =
      ∫ x : ℝ, f z x ∂μ := by
    rw [TraceCircleMeasure.mixed_energy (emb μ) (first_int hm) z hr,
      emb,integral_map Complex.measurable_ofReal.aemeasurable
      (show Measurable (fun u : ℂ => log (max (y^2) ‖u-z‖)) by fun_prop).aestronglyMeasurable]
  simp_rw [he]
  change _ = (∫ x, logLead p + ∑ z ∈ rootsOf p, f z x ∂μ) - logLead p
  rw [integral_add (integrable_const _) (integrable_finsetSum _ hf),integral_const,
    probReal_univ,one_smul,integral_finsetSum _ hf]
  ring

#print axioms mixed_sum
#print axioms emb_good
#print axioms emb_energy
#print axioms tail_int
end TraceEmbedding
end

