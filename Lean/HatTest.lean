import ChebUnit
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Analysis.Calculus.FDeriv.Measurable

/-!
The fundamental theorem of calculus against a probability on [0,1].
The distribution function uses closed lower rays, so the argument also
allows atoms at both endpoints and in the interior of the interval.
-/
noncomputable section
open MeasureTheory Filter ChebUnit
open scoped Classical
namespace HatTest

local instance intervalProbability : IsProbabilityMeasure (volume.restrict I) := by
  constructor
  simp [I,Real.volume_Icc]

variable {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {f : ℝ → ℝ}

def kernel (f : ℝ → ℝ) (x t : ℝ) : ℝ := if x ≤ t then deriv f t else 0

lemma derivative (hf : LipschitzWith 1 f) (t : ℝ) : ‖deriv f t‖ ≤ 1 := by
  simpa only [NNReal.coe_one] using norm_deriv_le_of_lipschitz (x₀:=t) hf

lemma kernel_int (μ : Measure ℝ) [IsProbabilityMeasure μ] (hf : LipschitzWith 1 f) :
    Integrable (Function.uncurry (kernel f)) (μ.prod (volume.restrict I)) := by
  have hm : Measurable (Function.uncurry (kernel f)) :=
    Measurable.ite (measurableSet_le measurable_fst measurable_snd)
      ((measurable_deriv f).comp measurable_snd) measurable_const
  apply (integrable_const (1:ℝ)).mono' hm.aestronglyMeasurable
  filter_upwards with p
  change ‖if p.1 ≤ p.2 then deriv f p.2 else 0‖ ≤ 1
  split
  · exact derivative hf _
  simp

lemma vertical (μ : Measure ℝ) (f : ℝ → ℝ) (t : ℝ) :
    (∫ x, kernel f x t ∂μ) = μ.real (Set.Iic t) * deriv f t := by
  have he : (fun x => kernel f x t) = (Set.Iic t).indicator (fun _ => deriv f t) := by
    ext x
    simp [kernel,Set.indicator]
  rw [he,integral_indicator measurableSet_Iic,setIntegral_const,smul_eq_mul]

lemma horizontal (hf : LipschitzWith 1 f) {x : ℝ} (hx : x ∈ I) :
    (∫ t in I, kernel f x t) = f 1 - f x := by
  have he : kernel f x = (Set.Ici x).indicator (deriv f) := by
    ext t
    simp [kernel,Set.indicator]
  have hi : Set.Ici x ∩ I = Set.Icc x 1 := by
    ext t
    exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,hx.1.trans h.1,h.2⟩⟩
  have ha : AbsolutelyContinuousOnInterval f x 1 :=
    hf.lipschitzOnWith.absolutelyContinuousOnInterval
  rw [he,integral_indicator measurableSet_Ici,Measure.restrict_restrict measurableSet_Ici,
    hi,integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hx.2,
    ha.integral_deriv_eq_sub]

theorem identity (hμ : ∀ᵐ x ∂μ, x ∈ I) (hf : LipschitzWith 1 f) :
    Integrable (fun t => μ.real (Set.Iic t) * deriv f t) (volume.restrict I) ∧
    (∫ t in I, μ.real (Set.Iic t) * deriv f t) = f 1 - ∫ x, f x ∂μ := by
  have hi := kernel_int μ hf
  have he : (fun t => μ.real (Set.Iic t) * deriv f t) =
      (fun t => ∫ x, kernel f x t ∂μ) := funext fun t => (vertical μ f t).symm
  have hj : Integrable f μ := by
    have hu : IntegrableOn f I μ := hf.continuous.continuousOn.integrableOn_compact isCompact_Icc
    rwa [IntegrableOn,Measure.restrict_eq_self_of_ae_mem hμ] at hu
  have ha : (fun x => ∫ t in I, kernel f x t) =ᵐ[μ] (fun x => f 1 - f x) :=
    hμ.mono fun _ hx => horizontal hf hx
  rw [he]
  refine ⟨hi.integral_prod_right,?_⟩
  rw [← integral_integral_swap (f:=kernel f) hi,integral_congr_ae ha,
    integral_sub (integrable_const _) hj,integral_const,probReal_univ,one_smul]

lemma cdf_int (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    Integrable (fun t => (μ.real (Set.Iic t) - ν.real (Set.Iic t))^2) (volume.restrict I) := by
  have hm (ρ : Measure ℝ) [IsProbabilityMeasure ρ] :
      Monotone (fun t => ρ.real (Set.Iic t)) :=
    fun _ _ h => measureReal_mono (Set.Iic_subset_Iic.mpr h)
  apply (integrable_const (1:ℝ)).mono'
    (((hm μ).measurable.sub (hm ν).measurable).pow_const 2).aestronglyMeasurable
  filter_upwards with t
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),← sq_abs]
  refine pow_le_one₀ (abs_nonneg _) (abs_sub_le_iff.mpr ⟨?_,?_⟩)
  · exact (sub_le_self _ measureReal_nonneg).trans measureReal_le_one
  exact (sub_le_self _ measureReal_nonneg).trans measureReal_le_one

theorem bound (hμ : ∀ᵐ x ∂μ, x ∈ I) (hν : ∀ᵐ x ∂ν, x ∈ I) (hf : LipschitzWith 1 f) :
    ((∫ x, f x ∂μ) - ∫ x, f x ∂ν)^2 ≤
      ∫ t in I, (μ.real (Set.Iic t) - ν.real (Set.Iic t))^2 := by
  obtain ⟨hi,he⟩ := identity hμ hf
  obtain ⟨hj,hh⟩ := identity hν hf
  let m := (∫ x, f x ∂μ) - ∫ x, f x ∂ν
  have ht : (∫ t in I, 2*m*(ν.real (Set.Iic t)*deriv f t - μ.real (Set.Iic t)*deriv f t)) ≤
      ∫ t in I, (μ.real (Set.Iic t)-ν.real (Set.Iic t))^2 + m^2 := by
    apply integral_mono ((hj.sub hi).const_mul _) ((cdf_int μ ν).add (integrable_const _))
    intro t
    simp only [Pi.sub_apply,Pi.add_apply]
    have hd : (deriv f t)^2 ≤ 1 := by
      rw [← sq_abs,← Real.norm_eq_abs]
      exact pow_le_one₀ (norm_nonneg _) (derivative hf t)
    have hm := mul_le_mul_of_nonneg_left hd (sq_nonneg m)
    linarith [sq_nonneg (μ.real (Set.Iic t) - ν.real (Set.Iic t) + m*deriv f t)]
  rw [integral_const_mul,integral_sub hj hi,he,hh,integral_add (cdf_int μ ν) (integrable_const _),
    integral_const,probReal_univ,one_smul] at ht
  unfold m at ht
  linarith

#print axioms HatTest.identity
#print axioms cdf_int
#print axioms HatTest.bound
end HatTest
