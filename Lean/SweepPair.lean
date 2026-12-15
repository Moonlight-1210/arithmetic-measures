import SweepTests
import SweepDouble
import ChebDiscriminant

/-! Finite comparison of interval energies with arithmetic pair sums.
Distinct factors incur no diagonal error. On the diagonal only the
cutoff depth divided by the degree is lost. -/
noncomputable section
open Real MeasureTheory TraceRoots TraceNormalize ChebUnit SweepTests SweepHeight
open SweepBase SweepDisk SweepDouble
open scoped Classical
namespace SweepPair

variable {R S : P}

lemma kernel (z w : ℂ) (N : ℕ) :
    log ‖z-w‖ - G z - G w + defect z*defect w/8 - (if z = w then (N:ℝ) else 0) ≤
      ∫ p, clip N p ∂(β z).prod (β w) := by
  by_cases h : z = w
  · subst w
    rw [if_pos rfl,sub_self,norm_zero,Real.log_zero]
    apply le_trans _ (self probability support z N)
    nlinarith [defect_nonneg z,defect_le z,defect_le_G z,G_nonneg z]
  rw [if_neg h,sub_zero]
  exact SweepDouble.pair probability support truncated h N

lemma correction (hR : Factor R) (hS : Factor S) (N : ℕ) :
    (∑ z ∈ rootsOf R, ∑ w ∈ rootsOf S, if z = w then (N:ℝ) else 0) =
      (if R = S then (S.natDegree:ℝ) * N else 0) := by
  simp only [Finset.sum_ite_eq]
  by_cases h : R = S
  · subst S
    rw [if_pos rfl,Finset.sum_congr rfl (fun z hz => if_pos hz :
      ∀ z ∈ rootsOf R, (if z ∈ rootsOf R then (N:ℝ) else 0) = N),
      Finset.sum_const,nsmul_eq_mul,count_roots hR.simple]
  rw [if_neg h]
  exact Finset.sum_eq_zero fun z hz => if_neg (Finset.disjoint_left.mp (hR.disjoint hS h) hz)

/-- The two rows can coincide. The loss on the left is the product
of the two average disk defects. -/
theorem finite (hR : Factor R) (hS : Factor S) (N : ℕ) :
    pairCost R S + loss R * loss S / 8 ≤
      (∫ p, clip N p ∂(law R hR : Measure ℝ).prod (law S hS : Measure ℝ)) +
      H R + H S + (if R = S then (N:ℝ) / R.natDegree else 0) := by
  have hr := ChebOrbit.pos hR
  have hs := ChebOrbit.pos hS
  have ht := Finset.sum_le_sum (s:=rootsOf R) fun z _ =>
    Finset.sum_le_sum (s:=rootsOf S) fun w _ => kernel z w N
  simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_const,
    nsmul_eq_mul,count_roots hR.simple,count_roots hS.simple,← Finset.sum_div,
    ← Finset.mul_sum,← Finset.sum_mul,correction hR hS] at ht
  rw [law,law,ProbabilityMeasure.coe_mk,ProbabilityMeasure.coe_mk,
    SweepMix.prod_integral hR hS probability support (continuous_clip N)]
  unfold pairCost height TraceRepulsion.pair loss H
  split_ifs at ht ⊢ with he
  · field_simp
    linarith
  · field_simp
    linarith

theorem diagonal (hR : Factor R) (N : ℕ) :
    log |(R.discr : ℝ)| / (R.natDegree:ℝ)^2 +
        2*logLead R/(R.natDegree:ℝ)^2 + loss R ^ 2 / 8 ≤
      (∫ p, clip N p ∂(law R hR : Measure ℝ).prod (law R hR : Measure ℝ)) +
      2 * H R + (N:ℝ) / R.natDegree := by
  have h := finite hR hR N
  rw [if_pos rfl,pairCost,height] at h
  linarith [ChebPair.discr_eq hR]

#print axioms kernel
#print axioms finite
#print axioms diagonal
end SweepPair
