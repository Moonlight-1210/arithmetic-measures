import RadialLinear
import RadialWeighted

/-!
A single linear control applies before minimization. After adding the
refunded cost, the radial measure satisfies every integer constraint
and yields simultaneous degree and exponential comparisons.
-/
noncomputable section
open Real MeasureTheory TraceRoots TraceNormalize ChebUnit ChebStability
open SweepBase SweepHeight SweepLimit RadialRefund
namespace RadialControl

def Strong (F : ℂ → ℂ) (C : ℝ) : Prop :=
  0 ≤ C ∧ ∀ R : P, Factor R → ∀ r : ℝ, 0 < r → r < 1 →
    objective F (RadialObjective.row r R) (H R + cost r R) ≤
      score F R + cost r R + C*(1-r)

variable {F : ℂ → ℂ} {C : ℝ} {R : P}

theorem average {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : P, Factor R → ∀ r : ℝ, 0 < r → r < 1 →
      (∫ x, f x ∂RadialObjective.row r R) -
        (∫ x, f x ∂SweepMix.mix R SweepDisk.β) ≤ C*(1-r) := by
  obtain ⟨C,hC,h⟩ := RadialLinear.smooth hf
  refine ⟨C,hC,?_⟩
  intro R hR r hr hr1
  have hi (z : ℂ) (_ : z ∈ rootsOf R) :=
    SweepMix.cont_int (RadialBase.support r z) hf.continuous
  have hj (z : ℂ) (_ : z ∈ rootsOf R) :=
    SweepMix.cont_int (SweepDisk.support z) hf.continuous
  have hs (z : ℂ) (_ : z ∈ rootsOf R) :
      (∫ x, f x ∂RadialBase.ν r z) - (∫ x, f x ∂SweepDisk.β z) ≤ C*(1-r) :=
    h (u z) (u_le z) r hr hr1
  have hh := Finset.sum_le_sum hs
  rw [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,count_roots hR.simple] at hh
  rw [RadialObjective.row,SweepMix.integral hR hi,SweepMix.integral hR hj,← sub_div,
    div_le_iff₀ (ChebOrbit.pos hR),mul_comm (C*(1-r))]
  exact hh

theorem strong (hF : Differentiable ℂ F) : ∃ C : ℝ, Strong F C := by
  obtain ⟨C,hC,h⟩ := average (f:=field F) hF.contDiff.real_of_complex
  refine ⟨C,hC,?_⟩
  intro R hR r hr hr1
  rw [score,objective,objective]
  linarith [h R hR r hr hr1]

theorem Strong.control (h : Strong F C) (hF : Differentiable ℂ F) :
    RadialWeighted.Control F C :=
  ⟨h.1,fun R hR r hr hr1 => (ChebUnit.lower hF (RadialRefund.feasible hR hr hr1)).trans
    (h.2 R hR r hr hr1)⟩

theorem Strong.bounds (h : Strong F C) (hF : Differentiable ℂ F) (hR : Factor R) :
    value F - score F R ≤ (2 * log ((R.natDegree:ℝ)+2) + 2+2*C)/R.natDegree ∧
    value F - score F R ≤ (6+2*C)*exp (-(R.natDegree:ℝ) * rebate R / 2) :=
  ⟨RadialWeighted.degree (h.control hF) hR,RadialWeighted.strong (h.control hF) hR⟩

theorem bound (hF : Differentiable ℂ F) :
    ∃ C : ℝ, Strong F C ∧ ∀ R : P, Factor R →
      value F - score F R ≤ (2 * log ((R.natDegree:ℝ)+2) + 2+2*C)/R.natDegree ∧
      value F - score F R ≤ (6+2*C)*exp (-(R.natDegree:ℝ) * rebate R / 2) := by
  obtain ⟨C,h⟩ := strong hF
  exact ⟨C,h,fun _ hR => h.bounds hF hR⟩

#print axioms average
#print axioms strong
#print axioms Strong.control
#print axioms Strong.bounds
#print axioms RadialControl.bound
end RadialControl
