import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
Averaging inverse distances in the complex plane. Two applications of
a one-dimensional square-root bound give a point avoiding every pole.
The list is indexed and may contain coincident points.
-/
noncomputable section
open MeasureTheory Real Filter Set
open scoped Classical
namespace TracePlane

def h := (Ioc (0:ℝ) 1).indicator (fun t => t ^ (-(1/2:ℝ)))
def g (a x : ℝ) := 1 + h (x-a) + h (a-x)
def unit : Measure ℝ := volume.restrict (Ioc 0 1)
local instance : IsProbabilityMeasure unit := ⟨by simp [unit,Real.volume_Ioc]⟩

lemma h_avg : ∫ t : ℝ, h t = 2 := by
  unfold h
  rw [integral_indicator measurableSet_Ioc,← intervalIntegral.integral_of_le zero_le_one,
    integral_rpow (Or.inl (by norm_num))]
  rw [Real.one_rpow,Real.zero_rpow (by norm_num)]
  norm_num

lemma h_int : Integrable h := by
  by_contra hn
  have hh := h_avg
  rw [integral_undef hn] at hh
  norm_num at hh

lemma h_nn (t : ℝ) : 0 ≤ h t := by
  unfold h
  by_cases ht : t ∈ Ioc (0:ℝ) 1
  · rw [indicator_of_mem ht]
    exact Real.rpow_nonneg ht.1.le _
  rw [indicator_of_notMem ht]

lemma g_nn (a x : ℝ) : 0 ≤ g a x := by unfold g; linarith [h_nn (x-a),h_nn (a-x)]

lemma g_lower (a x : ℝ) (hx : x ≠ a) : (√|x-a|)⁻¹ ≤ g a x := by
  have hl (t : ℝ) (ht : 0 < t) : (√t)⁻¹ ≤ 1 + h t := by
    by_cases hu : t ≤ 1
    · rw [h,indicator_of_mem (show t ∈ Ioc (0:ℝ) 1 from ⟨ht,hu⟩),
        Real.rpow_neg ht.le,← Real.sqrt_eq_rpow]
      linarith
    have h₁ : 1 ≤ √t := by simpa using Real.sqrt_le_sqrt (le_of_not_ge hu)
    exact (inv_le_one_of_one_le₀ h₁).trans (le_add_of_nonneg_right (h_nn _))
  unfold g
  rcases lt_or_gt_of_ne hx with he|he
  · rw [abs_sub_comm,abs_of_pos (sub_pos.mpr he)]
    linarith [hl (a-x) (sub_pos.mpr he),h_nn (x-a)]
  rw [abs_of_pos (sub_pos.mpr he)]
  linarith [hl (x-a) (sub_pos.mpr he),h_nn (a-x)]

lemma g_int (a : ℝ) : Integrable (g a) unit ∧ (∫ x, g a x ∂unit) ≤ 5 := by
  have hu : Integrable (fun x => h (x-a)) :=
    (measurePreserving_sub_right volume a).integrable_comp_of_integrable h_int
  have hv : Integrable (fun x => h (a-x)) :=
    (volume.measurePreserving_sub_left a).integrable_comp_of_integrable h_int
  have hu' : Integrable (fun x => h (x-a)) unit := hu.integrableOn
  have hv' : Integrable (fun x => h (a-x)) unit := hv.integrableOn
  have h₁ : (∫ x, h (x-a) ∂unit) ≤ 2 := by
    refine (setIntegral_le_integral hu (Eventually.of_forall fun x => h_nn (x-a))).trans ?_
    rw [integral_sub_right_eq_self,h_avg]
  have h₂ : (∫ x, h (a-x) ∂unit) ≤ 2 := by
    refine (setIntegral_le_integral hv (Eventually.of_forall fun x => h_nn (a-x))).trans ?_
    rw [integral_sub_left_eq_self,h_avg]
  have hh : Integrable (fun x => 1 + h (x-a)) unit := (integrable_const _).add hu'
  refine ⟨hh.add hv',?_⟩
  unfold g
  rw [integral_add hh hv',integral_add (integrable_const _) hu',integral_const,
    probReal_univ,one_smul]
  linarith

variable {ι : Type*}

lemma line (S : Finset ι) (a w : ι → ℝ) (hw : ∀ i ∈ S, 0 ≤ w i) :
    ∃ x ∈ Ioc (0:ℝ) 1, (∀ i ∈ S, x ≠ a i) ∧
      ∑ i ∈ S, w i * g (a i) x ≤ 5 * ∑ i ∈ S, w i := by
  have he : ∀ᵐ x ∂unit, x ∈ Ioc (0:ℝ) 1 ∧ ∀ i ∈ S, x ≠ a i := by
    refine (ae_restrict_mem measurableSet_Ioc).and ((eventually_all_finset S).mpr ?_)
    intro i _
    apply ae_restrict_of_ae
    rw [ae_iff]
    simp
  let F (i : ι) (x : ℝ) := w i * g (a i) x
  have hf (i : ι) (_ : i ∈ S) : Integrable (F i) unit :=
    (g_int (a i)).1.const_mul _
  obtain ⟨x,hx,hh⟩ := exists_notMem_null_le_integral
    (integrable_finsetSum S hf) (ae_iff.mp he)
  have hx' := not_not.mp (show ¬¬ (x ∈ Ioc (0:ℝ) 1 ∧ ∀ i ∈ S, x ≠ a i) from hx)
  refine ⟨x,hx'.1,hx'.2,hh.trans ?_⟩
  rw [integral_finsetSum S hf,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  unfold F
  rw [integral_const_mul,mul_comm 5]
  exact mul_le_mul_of_nonneg_left (g_int (a i)).2 (hw i hi)

theorem plane (S : Finset ι) (a : ι → ℂ) (w : ι → ℝ) (hw : ∀ i ∈ S, 0 ≤ w i) :
    ∃ z : ℂ, ‖z‖ ≤ 2 ∧ (∀ i ∈ S, z ≠ a i) ∧
      ∑ i ∈ S, w i * ‖z-a i‖⁻¹ ≤ 25 * ∑ i ∈ S, w i := by
  obtain ⟨x,hx,hx',hx''⟩ := line S (fun i => (a i).re) w hw
  obtain ⟨y,hy,hy',hy''⟩ := line S (fun i => (a i).im) (fun i => w i * g (a i).re x)
    (fun i hi => mul_nonneg (hw i hi) (g_nn _ _))
  let z : ℂ := ⟨x,y⟩
  have hz : ‖z‖ ≤ 2 := by
    have h₁ : ‖z‖ ≤ |x|+|y| := Complex.norm_le_abs_re_add_abs_im z
    rw [abs_of_pos hx.1,abs_of_pos hy.1] at h₁
    linarith [hx.2,hy.2]
  refine ⟨z,hz,fun i hi e => hx' i hi (congrArg Complex.re e),?_⟩
  refine le_trans ?_ (hy''.trans (by linarith))
  apply Finset.sum_le_sum
  intro i hi
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (hw i hi)
  have h₁ : |x-(a i).re| ≤ ‖z-a i‖ := Complex.abs_re_le_norm (z-a i)
  have h₂ : |y-(a i).im| ≤ ‖z-a i‖ := Complex.abs_im_le_norm (z-a i)
  have hu : √|x-(a i).re| * √|y-(a i).im| ≤ ‖z-a i‖ := by
    rw [← Real.sqrt_mul (abs_nonneg _)]
    exact (Real.sqrt_le_iff.mpr ⟨norm_nonneg _,by rw [sq]; exact mul_le_mul h₁ h₂ (abs_nonneg _) (norm_nonneg _)⟩)
  have hv : 0 < √|x-(a i).re| * √|y-(a i).im| :=
    mul_pos (Real.sqrt_pos.mpr (abs_pos.mpr (sub_ne_zero.mpr (hx' i hi))))
      (Real.sqrt_pos.mpr (abs_pos.mpr (sub_ne_zero.mpr (hy' i hi))))
  have h₃ := inv_anti₀ hv hu
  rw [mul_inv] at h₃
  exact h₃.trans (mul_le_mul (g_lower _ _ (hx' i hi)) (g_lower _ _ (hy' i hi))
    (by positivity) (g_nn _ _))

theorem basepoint (S : Finset ι) (a : ι → ℂ) (w : ι → ℝ) (hw : ∀ i ∈ S, 0 ≤ w i)
    {R : ℝ} (hR : 0 < R) (hM : (∑ i ∈ S, w i) ≤ R) :
    ∃ z : ℂ, ‖z‖ ≤ 100*R ∧ (∀ i ∈ S, z ≠ a i) ∧
      ∑ i ∈ S, w i * ‖z-a i‖⁻¹ ≤ 1/2 := by
  let r := 50*R
  have hr : 0 < r := by unfold r; positivity
  have hrc : (r:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  obtain ⟨z,hz,hn,hu⟩ := plane S (fun i => a i/(r:ℂ)) w hw
  refine ⟨r*z,?_,?_,?_⟩
  · rw [norm_mul,Complex.norm_real,norm_of_nonneg hr.le]
    have hh := mul_le_mul_of_nonneg_left hz hr.le
    unfold r at *
    linarith
  · intro i hi e
    exact hn i hi ((eq_div_iff hrc).mpr ((mul_comm _ _).trans e))
  have hh (i : ι) : w i * ‖(r:ℂ)*z-a i‖⁻¹ =
      r⁻¹ * (w i * ‖z-a i/(r:ℂ)‖⁻¹) := by
    rw [show (r:ℂ)*z-a i = (r:ℂ)*(z-a i/(r:ℂ)) by rw [mul_sub,mul_div_cancel₀ _ hrc],
      norm_mul,Complex.norm_real,norm_of_nonneg hr.le,mul_inv]
    ring
  simp_rw [hh,← Finset.mul_sum]
  rw [inv_mul_le_iff₀ hr]
  unfold r
  linarith

#print axioms plane
#print axioms basepoint
end TracePlane
end

