import TraceOsc
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
A bounded-potential part of a probability of finite logarithmic energy.
The selection uses Markov's inequality and Fatou's lemma. Bounded support
is not assumed. The final theorem removes GoodPart as a hypothesis.
-/
noncomputable section
open MeasureTheory Real Filter Set TraceCover TraceChain
open scoped Classical ENNReal Topology
namespace TraceGood

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] [NullSingletonClass μ]

def pot (μ : Measure ℝ) (z : ℝ) := ∫⁻ y, ENNReal.ofReal (loss (y-z)) ∂μ

def total (μ : Measure ℝ) := ∫ u : ℝ × ℝ, loss (u.2-u.1) ∂μ.prod μ

def level (μ : Measure ℝ) := 2*(total μ+1)

def region (μ : Measure ℝ) := {z : ℝ | pot μ z < ENNReal.ofReal (level μ)}

def part (μ : Measure ℝ) := (μ (region μ))⁻¹ • μ.restrict (region μ)

lemma total_nn (ν : Measure ℝ) : 0 ≤ total ν :=
  integral_nonneg (fun _ => le_max_left _ _)

lemma level_pos (ν : Measure ℝ) : 0 < level ν := by unfold level; linarith [total_nn ν]

omit [NullSingletonClass μ] in
lemma pot_meas : Measurable (pot μ) := by
  apply Measurable.lintegral_prod_right
  unfold Function.uncurry loss
  fun_prop

omit [NullSingletonClass μ] in
lemma region_meas : MeasurableSet (region μ) :=
  measurableSet_lt pot_meas measurable_const

omit [NullSingletonClass μ] in
lemma region_mass (hi : Integrable (fun u : ℝ×ℝ => loss (u.2-u.1)) (μ.prod μ)) :
    1/2 ≤ μ.real (region μ) := by
  have he : (∫⁻ x : ℝ, pot μ x ∂μ) = ENNReal.ofReal (total μ) := by
    unfold total
    rw [ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall (fun _ => le_max_left _ _)),
      lintegral_prod _ (by unfold loss; fun_prop)]
    rfl
  have hm := mul_meas_ge_le_lintegral (μ:=μ) (pot_meas (μ:=μ)) (ENNReal.ofReal (level μ))
  rw [he] at hm
  have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hm
  have hc : {x | ENNReal.ofReal (level μ) ≤ pot μ x} = (region μ)ᶜ := by
    ext x
    simp [region]
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (level_pos μ).le,
    ENNReal.toReal_ofReal (total_nn μ),hc,← measureReal_def,
    measureReal_compl region_meas,probReal_univ] at h
  apply le_of_mul_le_mul_left _ (level_pos μ)
  unfold level at *
  linarith

omit [IsProbabilityMeasure μ] in
lemma closure_bound {x : ℝ} (hx : x ∈ closure (region μ)) :
    pot μ x ≤ ENNReal.ofReal (level μ) := by
  obtain ⟨u,hu,ht⟩ := mem_closure_iff_seq_limit.mp hx
  let f (n : ℕ) (y : ℝ) := ENNReal.ofReal (loss (y-u n))
  have hm (n : ℕ) : Measurable (f n) := by unfold f loss; fun_prop
  have hne : ∀ᵐ y ∂μ, y ≠ x := by rw [ae_iff]; simp
  have he : (fun y => ENNReal.ofReal (loss (y-x))) ≤ᵐ[μ]
      (fun y => liminf (fun n => f n y) atTop) := by
    filter_upwards [hne] with y hy
    have hc : ContinuousAt (fun t : ℝ => loss (y-t)) x := by
      unfold loss
      fun_prop (disch := exact (abs_pos.mpr (sub_ne_zero.mpr hy)).ne')
    exact (ENNReal.tendsto_ofReal (hc.tendsto.comp ht)).liminf_eq.ge
  refine (lintegral_mono_ae he).trans ((lintegral_liminf_le hm).trans ?_)
  exact liminf_le_of_frequently_le (Eventually.frequently
    (Eventually.of_forall fun i => (show pot μ (u i) < _ from hu i).le))

omit [IsProbabilityMeasure μ] in
lemma closure_good {x : ℝ} (hx : x ∈ closure (region μ)) :
    Integrable (fun y => loss (y-x)) μ ∧
    (∫ y, loss (y-x) ∂μ) ≤ level μ := by
  have hh := closure_bound hx
  have hm : AEStronglyMeasurable (fun y : ℝ => loss (y-x)) μ := by
    apply Measurable.aestronglyMeasurable; unfold loss; fun_prop
  have hn : 0 ≤ᵐ[μ] (fun y => loss (y-x)) :=
    Eventually.of_forall fun _ => le_max_left _ _
  have hi : Integrable (fun y => loss (y-x)) μ :=
    ⟨hm,(hasFiniteIntegral_iff_ofReal hn).mpr (lt_of_le_of_lt hh ENNReal.ofReal_lt_top)⟩
  refine ⟨hi,?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae hn hm]
  have hu := ENNReal.toReal_mono ENNReal.ofReal_ne_top hh
  rw [ENNReal.toReal_ofReal (level_pos μ).le] at hu
  exact hu

lemma shift {x y z : ℝ} (h : dist z x ≤ dist z y) (hne : y ≠ x) :
    loss (y-z) ≤ loss (y-x) + 2 := by
  have hx := abs_pos.mpr (sub_ne_zero.mpr hne)
  have hdist : |y-x| ≤ 2*|y-z| := by
    rw [Real.dist_eq,Real.dist_eq,abs_sub_comm z y] at h
    linarith [abs_sub_le y z x]
  have hy : 0 < |y-z| := by linarith
  have hu := Real.log_le_log hx hdist
  rw [Real.log_mul two_ne_zero hy.ne'] at hu
  unfold loss
  exact max_le (by linarith [le_max_left 0 (-log |y-x|)])
    (by linarith [le_max_right 0 (-log |y-x|),Real.log_le_self (show (0:ℝ) ≤ 2 by norm_num)])

omit [NullSingletonClass μ] in
lemma scale_control {S : Set ℝ} (hS : 1/2 ≤ μ.real S) :
    μ S ≠ 0 ∧ ((μ S)⁻¹).toReal ≤ 2 := by
  have hpos : 0 < μ.real S := by linarith
  refine ⟨(measureReal_ne_zero_iff (measure_ne_top μ S)).mp hpos.ne',?_⟩
  rw [ENNReal.toReal_inv,← measureReal_def,inv_le_iff_one_le_mul₀ hpos]
  linarith

omit [NullSingletonClass μ] in
lemma part_prob (hS : 1/2 ≤ μ.real (region μ)) : IsProbabilityMeasure (part μ) := by
  constructor
  rw [part,Measure.smul_apply,Measure.restrict_apply_univ,smul_eq_mul]
  exact ENNReal.inv_mul_cancel (scale_control hS).1 (measure_ne_top _ _)

omit [NullSingletonClass μ] in
lemma transfer (hS : 1/2 ≤ μ.real (region μ)) (f : ℝ → ℝ) (hf : Integrable f μ) :
    Integrable f (part μ) ∧ (∫ x, |f x| ∂part μ) ≤ 2 * ∫ x, |f x| ∂μ := by
  obtain ⟨hn,hc⟩ := scale_control hS
  refine ⟨hf.integrableOn.smul_measure (ENNReal.inv_ne_top.mpr hn),?_⟩
  rw [part,integral_smul_measure,smul_eq_mul]
  have hu := setIntegral_le_integral (s:=region μ) hf.abs (Eventually.of_forall fun x =>
    abs_nonneg (f x))
  exact mul_le_mul hc hu (integral_nonneg fun x => abs_nonneg (f x)) (by norm_num)

lemma bounded (hS : 1/2 ≤ μ.real (region μ)) :
    BoundedPotential (part μ) (2*(level μ+2)) := by
  intro z
  obtain ⟨hn,hc⟩ := scale_control hS
  have hne : (region μ).Nonempty := nonempty_of_measure_ne_zero hn
  obtain ⟨x,hx,hxz⟩ := Metric.exists_mem_closure_infDist_eq_dist hne z
  obtain ⟨hi,hu⟩ := closure_good hx
  have hneq : ∀ᵐ y ∂μ, y ≠ x := by rw [ae_iff]; simp
  have he : (fun y => loss (y-z)) ≤ᵐ[μ.restrict (region μ)] (fun y => loss (y-x)+2) := by
    filter_upwards [ae_restrict_mem region_meas,ae_restrict_of_ae hneq] with y hy hy'
    exact shift (hxz.ge.trans (Metric.infDist_le_dist_of_mem hy)) hy'
  have hh : Integrable (fun y => loss (y-x)+2) μ := hi.add (integrable_const _)
  have hj : Integrable (fun y => loss (y-z)) (μ.restrict (region μ)) := by
    refine hh.integrableOn.mono' (by apply Measurable.aestronglyMeasurable; unfold loss; fun_prop) ?_
    filter_upwards [he] with y hy
    rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ loss (y-z) from le_max_left _ _)]
    exact hy
  refine ⟨hj.smul_measure (ENNReal.inv_ne_top.mpr hn),?_⟩
  have ht := (integral_mono_ae hj hh.integrableOn he).trans
    (setIntegral_le_integral hh (Eventually.of_forall (fun y =>
      add_nonneg (show 0 ≤ loss (y-x) from le_max_left _ _) (by norm_num))))
  rw [integral_add hi (integrable_const _),integral_const,probReal_univ,one_smul] at ht
  rw [part,integral_smul_measure,smul_eq_mul]
  exact mul_le_mul hc (ht.trans (add_le_add hu le_rfl))
    (integral_nonneg (fun _ => le_max_left _ _)) (by norm_num)

def finiteLog (ν : Measure ℝ) : Prop :=
  Integrable (fun u : ℝ×ℝ => log |u.1-u.2|) (ν.prod ν)

def K (ν : Measure ℝ) := 2*(level ν+2)

lemma K_pos (ν : Measure ℝ) : 0 < K ν := by unfold K; linarith [level_pos ν]

omit [IsProbabilityMeasure μ] [NullSingletonClass μ] in
lemma integrable_loss (hi : finiteLog μ) :
    Integrable (fun u : ℝ×ℝ => loss (u.2-u.1)) (μ.prod μ) := by
  unfold finiteLog at hi
  refine hi.abs.mono' (by apply Measurable.aestronglyMeasurable; unfold loss; fun_prop) ?_
  refine Eventually.of_forall fun u => ?_
  rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ loss (u.2-u.1) from le_max_left _ _),
    loss,abs_sub_comm u.2 u.1]
  exact max_le (abs_nonneg _) (neg_le_abs _)

theorem good (hi : finiteLog μ) :
    IsProbabilityMeasure (part μ) ∧ NullSingletonClass (part μ) ∧ GoodPart μ (part μ) (K μ) := by
  have hS := region_mass (integrable_loss hi)
  refine ⟨part_prob hS,?_,bounded hS,transfer hS⟩
  unfold part
  constructor
  intro x
  rw [Measure.smul_apply,measure_singleton,smul_zero]

open TraceOsc

/-- The only remaining energy input is equal-mass negativity for the
regularized root measures. Sharp dual approximation is a separate input. -/
theorem vanishing {E : ℝ} (hm : TraceSupport.Arithmetic μ) (hi : finiteLog μ)
    (hpos : 0 ≤ E) (hneg : EnergyInput μ E) (h : Sharp μ) : E = 0 := by
  obtain ⟨h₁,h₂,h₃⟩ := good hi
  exact TraceOsc.vanishing hm h₃ (K_pos μ).le hpos hneg h

#print axioms good
#print axioms vanishing
end TraceGood
end

