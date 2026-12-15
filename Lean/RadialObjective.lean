import RadialField
import RadialEnergy
import SweepExceptional
import SweepFixed
import ChebRate

/-! Arithmetic estimates for a single finite orbit, at every repair
radius. The fixed exceptional tests share a single error budget. -/
noncomputable section
open Real MeasureTheory Filter TraceRoots TraceNormalize ChebUnit ChebStability
open SweepHeight SweepTests SweepLimit RadialBase RadialRepair
open scoped Classical Topology
namespace RadialObjective

def allowance (r : ℝ) (R : P) := H R + cost r R
def row (r : ℝ) (R : P) := SweepMix.mix R (ν r)
def error (C r : ℝ) (R : P) := cost r R + C * sqrt (1-r)

def Control (F : ℂ → ℂ) (C : ℝ) : Prop :=
  0 ≤ C ∧ ∀ (R : P), Factor R → ∀ r : ℝ, 0 < r → r < 1 →
    objective F (row r R) (allowance r R) ≤ score F R + error C r R

variable {F : ℂ → ℂ} {R : P} {r C K : ℝ}

theorem control (hF : Differentiable ℂ F) : ∃ C : ℝ, Control F C := by
  obtain ⟨C,hC,h⟩ := RadialField.bound hF
  refine ⟨C,hC,?_⟩
  intro R hR r hr hr1
  have hi (z : ℂ) (_ : z ∈ rootsOf R) :=
    SweepMix.cont_int (RadialBase.support r z) (continuous_field hF)
  have hj (z : ℂ) (_ : z ∈ rootsOf R) :=
    SweepMix.cont_int (SweepDisk.support z) (continuous_field hF)
  have hh := Finset.sum_le_sum (s:=rootsOf R) fun z _ => (abs_le.mp (h r hr hr1 z)).2
  rw [Finset.sum_sub_distrib, Finset.sum_const,nsmul_eq_mul,count_roots hR.simple] at hh
  rw [score,objective,objective,row,allowance,error,SweepMix.integral hR hi,
    SweepMix.integral hR hj]
  have hd := ChebOrbit.pos hR
  field_simp
  linarith

theorem lower_bound (hF : Differentiable ℂ F) (hc : Control F C) (hR : Factor R)
    (hr : 0 < r) (hr1 : r < 1) : value F ≤ score F R + error C r R :=
  (lower hF (RadialRepair.feasible hR hr hr1)).trans (hc.2 R hR r hr hr1)

def res (R p : P) := log |((Polynomial.resultant R p R.natDegree p.natDegree : ℤ):ℝ)| /
  R.natDegree

def fixedCost (r : ℝ) (R p : P) := res R p + loss R * total p / 8 +
  (RadialEnergy.L r / R.natDegree) * p.natDegree

theorem fixed (hF : Differentiable ℂ F) (hc : Control F C) (hk : ChebExceptional.Ready F K)
    (hR : Factor R) (hr : 0 < r) (hr1 : r < 1)
    (S : Finset P) (hs : ∀ p ∈ S, SweepExceptional.Low F p) (hn : R ∉ S) :
    ∑ p ∈ S, SweepExceptional.weight F K p * fixedCost r R p ≤
      score F R + error C r R - value F := by
  have hv := SweepExceptional.total_slack hF hk (RadialRepair.feasible hR hr hr1) S hs
  refine le_trans ?_ (hv.trans (sub_le_sub (hc.2 R hR r hr hr1) le_rfl))
  refine Finset.sum_le_sum fun p hp => mul_le_mul_of_nonneg_left ?_
    (SweepExceptional.positive hF hk (hs p hp)).2.le
  have ht := SweepFixed.radial hR (hs p hp).factor (fun he => hn (he.symm ▸ hp)) hr hr1
  unfold ChebExceptional.slack at *
  unfold fixedCost res RadialEnergy.L cost
  linarith

#print axioms control
#print axioms lower_bound
#print axioms fixed
end RadialObjective
