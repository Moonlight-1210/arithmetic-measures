import RadialRate

/-! Finite transport for the original complex roots tested with bounded
Lipschitz functions. The probability on the other side satisfies
every arithmetic constraint. -/
noncomputable section
open Real MeasureTheory Filter TraceRoots TraceNormalize ChebUnit SweepTests
open SweepBase SweepHeight SweepConjugates RadialObjective
open scoped Classical
namespace RadialTransport

def Test (f : ℂ → ℝ) := ∀ z w, |f z - f w| ≤ min 1 ‖z-w‖
def realPart (f : ℂ → ℝ) (x : ℝ) := f (x:ℂ)

variable {f : ℂ → ℝ} {R : P} {r : ℝ}

lemma lip (hf : Test f) : LipschitzWith 1 (realPart f) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  simp only [NNReal.coe_one,one_mul,Real.dist_eq,realPart]
  simpa only [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] using
    (hf x y).trans (min_le_right _ _)

lemma atom (hf : Test f) (z : ℂ) (b : ℝ) :
    2*b*(f z - ∫ x : ℝ, realPart f x ∂SweepDisk.β z) ≤ b^2 + 2 * defect z := by
  have hi := SweepMix.cont_int (SweepDisk.support z) (lip hf).continuous
  have hj : Integrable (fun x : ℝ => (min 1 ‖(x:ℂ)-z‖)^2) (SweepDisk.β z) :=
    SweepTransport.cost_int z
  have hu (x : ℝ) :
      2*b*(f z - realPart f x) ≤ b^2 + (min 1 ‖(x:ℂ)-z‖)^2 := by
    have hh : |f z - realPart f x| ≤ min 1 ‖(x:ℂ)-z‖ := by
      rw [norm_sub_rev]
      exact hf z x
    nlinarith [sq_nonneg (b - (f z - realPart f x)),
      pow_le_pow_left₀ (abs_nonneg _) hh 2, sq_abs (f z - realPart f x)]
  have hs := integral_mono (((integrable_const (f z)).sub hi).const_mul (2*b))
    ((integrable_const (b^2)).add hj) hu
  simp only [Pi.add_apply,Pi.sub_apply] at hs
  rw [integral_const_mul,integral_sub (integrable_const _) hi,integral_const,
    integral_add (integrable_const _) hj,integral_const,probReal_univ,one_smul,one_smul] at hs
  exact hs.trans (add_le_add le_rfl (SweepTransport.bound z))

theorem swept (hR : Factor R) (hf : Test f) :
    |(∫ z, f z ∂(orbit R hR : Measure ℂ)) -
      ∫ x, realPart f x ∂(law R hR : Measure ℝ)| ≤ sqrt (2 * loss R) := by
  have hb (b : ℝ) :
      2*b*((∫ z, f z ∂(orbit R hR : Measure ℂ)) -
        ∫ x, realPart f x ∂(law R hR : Measure ℝ)) ≤ b^2 + 2 * loss R := by
    have h := Finset.sum_le_sum (s:=rootsOf R) fun z _ => atom hf z b
    rw [← Finset.mul_sum,Finset.sum_sub_distrib,Finset.sum_add_distrib,
      Finset.sum_const,nsmul_eq_mul,count_roots hR.simple,← Finset.mul_sum] at h
    have hd := ChebOrbit.pos hR
    rw [orbit_integral,law,ProbabilityMeasure.coe_mk,SweepMix.integral hR (fun z _ =>
      SweepMix.cont_int (SweepDisk.support z) (lip hf).continuous),loss]
    field_simp
    linarith
  rw [← sqrt_sq_eq_abs]
  apply sqrt_le_sqrt
  linarith [hb ((∫ z, f z ∂(orbit R hR : Measure ℂ)) -
    ∫ x, realPart f x ∂(law R hR : Measure ℝ))]

theorem radial (hR : Factor R) (hf : Test f) (hr : 0 < r) (hr1 : r < 1) :
    |(∫ x, realPart f x ∂(law R hR : Measure ℝ)) - ∫ x, realPart f x ∂row r R| ≤
      sqrt (1-r) := by
  have hi := (lip hf).continuous
  have h (z : ℂ) :
      |(∫ x, realPart f x ∂SweepDisk.β z) -
        ∫ x, realPart f x ∂RadialBase.ν r z| ≤ sqrt (1-r) := by
    rw [abs_sub_comm]
    refine le_trans (RadialField.lipschitz hi (show (0:ℝ) ≤ 1 by norm_num) ?_
      hr hr1 (u_le z)) (by simp)
    intro x _ y _
    simpa only [dist_eq_norm,NNReal.coe_one] using (lip hf).dist_le_mul y x
  have ht := Finset.sum_le_sum (s:=rootsOf R) fun z _ => h z
  rw [Finset.sum_const,nsmul_eq_mul,count_roots hR.simple] at ht
  have hd := ChebOrbit.pos hR
  rw [law,ProbabilityMeasure.coe_mk,row,SweepMix.integral hR
    (fun z _ => SweepMix.cont_int (SweepDisk.support z) hi),SweepMix.integral hR
    (fun z _ => SweepMix.cont_int (RadialBase.support r z) hi),← sub_div,
    ← Finset.sum_sub_distrib,abs_div,abs_of_pos hd,div_le_iff₀ hd,mul_comm]
  exact (Finset.abs_sum_le_sum_abs _ _).trans ht

theorem bound (hR : Factor R) (hf : Test f) (hr : 0 < r) (hr1 : r < 1) :
    |(∫ z, f z ∂(orbit R hR : Measure ℂ)) - ∫ x, realPart f x ∂row r R| ≤
      sqrt (2 * loss R) + sqrt (1-r) :=
  (abs_sub_le _ _ _).trans (add_le_add (swept hR hf) (radial hR hf hr hr1))

#print axioms swept
#print axioms radial
#print axioms bound
end RadialTransport
