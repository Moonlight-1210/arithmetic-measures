import SweepDisk
import SweepTests
import ChebExceptional

/-!
Clipped polynomial tests for arbitrary swept orbits. The single-kernel
comparison preserves the cutoff on both sides and retains the Green
correction, even when the two points coincide. The polynomial estimate
therefore also applies when the test is the orbit's own polynomial.
-/

noncomputable section
open MeasureTheory Real TraceRoots TraceNormalize SweepBase SweepDisk SweepHeight
open scoped Classical
namespace SweepDiagonal

variable {R p : P} {t : ℝ}

lemma kernel_int (z w : ℂ) (ht : 0 < t) :
    Integrable (fun x : ℝ => log (max (t^2) ‖(x:ℂ)-w‖)) (β z) :=
  SweepMix.cont_int (SweepDisk.support z)
    ((continuous_const.max (Complex.continuous_ofReal.sub continuous_const).norm).log
      fun _ => (lt_max_of_lt_left (pow_pos ht 2)).ne')

/-- No diagonal exclusion is needed when the source is clipped as well. -/
theorem kernel (z w : ℂ) (ht : 0 < t) :
    log (max (t^2) ‖z-w‖) - G z + defect z * defect w / 8 ≤
      ∫ x : ℝ, log (max (t^2) ‖(x:ℂ)-w‖) ∂β z := by
  have hi := kernel_int z w ht
  rcases le_total (t^2) ‖z-w‖ with h|h
  · have hn := sub_ne_zero.mp (norm_pos_iff.mp ((pow_pos ht 2).trans_le h))
    rw [max_eq_right h]
    obtain ⟨ha,hj,_⟩ := SweepDisk.potential hn
    apply (SweepDisk.strengthened hn).trans
    exact integral_mono_ae hj hi (ha.mono fun x hx =>
      log_le_log (norm_pos_iff.mpr (sub_ne_zero.mpr hx)) (le_max_right _ _))
  rw [max_eq_left h]
  have hd : defect z * defect w ≤ 2 * G z :=
    (mul_le_of_le_one_right (defect_nonneg z) (defect_le w)).trans (defect_le_G z)
  have he : (∫ _ : ℝ, log (t^2) ∂β z) = log (t^2) := by
    rw [integral_const,probReal_univ,one_smul]
  refine le_trans ?_ (integral_mono (integrable_const (log (t^2))) hi
    fun x => log_le_log (pow_pos ht 2) (le_max_left _ _))
  linarith [G_nonneg z]

theorem point (hp : Factor p) (z : ℂ) (ht : 0 < t) :
    truncated p z t - p.natDegree * G z +
      defect z * (∑ w ∈ rootsOf p, defect w) / 8 ≤
      ∫ x : ℝ, truncated p x t ∂β z := by
  have hi (w : ℂ) (_ : w ∈ rootsOf p) := kernel_int z w ht
  have hl := Finset.sum_le_sum (s:=rootsOf p) fun w _ => kernel z w ht
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_const,
    nsmul_eq_mul,count_roots hp.simple,← Finset.sum_div,← Finset.mul_sum] at hl
  unfold TraceRoots.truncated
  rw [integral_add (integrable_const _) (integrable_finsetSum _ hi),
    integral_const,probReal_univ,one_smul,integral_finsetSum _ hi]
  linarith

theorem bound (hR : Factor R) (hp : Factor p) (ht : 0 < t) :
    Integrable (fun x : ℝ => truncated p x t) (SweepTests.law R hR : Measure ℝ) ∧
    -H R * p.natDegree + loss R * (∑ w ∈ rootsOf p, defect w) / 8 +
      (if R = p then (log |(R.discr:ℝ)| + 2*logLead R) / R.natDegree + 2*log t else 0)
      ≤ ∫ x : ℝ, truncated p x t ∂(SweepTests.law R hR : Measure ℝ) := by
  have hi (z : ℂ) (_ : z ∈ rootsOf R) :=
    ChebCut.cut_integrable (SweepDisk.ae_interval z) p ht
  have hl := Finset.sum_le_sum (s:=rootsOf R) fun z _ => point hp z ht
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,
    ← Finset.sum_div,← Finset.sum_mul] at hl
  have hd := ChebOrbit.pos hR
  have hc := ChebObstruction.single_bound hR hp ht
  rw [ChebObstruction.charge,one_div,log_inv] at hc
  rw [SweepTests.law,ProbabilityMeasure.coe_mk]
  refine ⟨SweepMix.integrable hR hi,?_⟩
  rw [SweepMix.integral hR hi,H,loss]
  by_cases he : R = p
  · rw [if_pos he.symm] at hc
    rw [if_pos he]
    field_simp
    linarith
  rw [if_neg (Ne.symm he)] at hc
  rw [if_neg he]
  field_simp
  linarith

#print axioms kernel
#print axioms point
#print axioms bound
end SweepDiagonal
