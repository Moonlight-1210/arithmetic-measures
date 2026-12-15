import RadialObjective
import SweepClassical

/-!
Exact minimization of the uniform radial repair cost in the unweighted
problem. The resulting estimate applies in every positive degree.
-/
noncomputable section
open Real TraceRoots TraceNormalize ChebUnit ChebStability
open SweepHeight RadialObjective RadialRepair
namespace RadialSharp

variable {R : P} {r d : ℝ}

theorem control : Control (fun _ => 0) 0 := by
  refine ⟨le_rfl,?_⟩
  intro R _ r _ _
  simp [SweepClassical.score_zero,objective,field,allowance,error]

theorem sharp (hR : Factor R) (hr : 0 < r) (hr1 : r < 1) :
    ChebValue.value I ≤ H R + cost r R := by
  simpa only [value_zero,SweepClassical.score_zero,error,zero_mul,add_zero] using
    lower_bound (differentiable_const _) control hR hr hr1

def radius (d : ℝ) := d/(d+2)

lemma pos (hd : 0 < d) : 0 < radius d := by unfold radius; positivity

lemma lt (hd : 0 < d) : radius d < 1 := by
  rw [radius, div_lt_iff₀ (by positivity : 0 < d + 2)]
  linarith

lemma gap (hd : 0 < d) : 1-radius d = 2/(d+2) := by
  unfold radius
  field_simp
  ring

lemma numerator (hd : 0 < d) :
    log 4 - 2*log (1-radius d) = 2*log (d+2) := by
  rw [gap hd,log_div (by norm_num) (by positivity),show (4:ℝ) = 2*2 by norm_num,
    log_mul (by norm_num) (by norm_num)]
  ring

lemma neg_log (hd : 0 < d) : -log (radius d) = log (1+2/d) := by
  rw [← log_inv, radius, inv_div]
  congr 1
  field_simp

theorem cost_eq (hR : Factor R) :
    cost (radius R.natDegree) R =
      2*log ((R.natDegree:ℝ)+2)/R.natDegree + log (1+2/(R.natDegree:ℝ)) := by
  rw [cost,numerator (ChebOrbit.pos hR),sub_eq_add_neg,neg_log (ChebOrbit.pos hR)]

/-- The minimizer of the uniform cost is d/(d+2). -/
theorem optimal (hR : Factor R) (hr : 0 < r) (hr1 : r < 1) :
    cost (radius R.natDegree) R ≤ cost r R := by
  have hd := ChebOrbit.pos hR
  set d := (R.natDegree:ℝ)
  have ha := pos hd
  have hb := sub_pos.mpr (lt hd)
  have hq := sub_pos.mpr hr1
  have h₁ := log_le_sub_one_of_pos (div_pos hr ha)
  have h₂ := log_le_sub_one_of_pos (div_pos hq hb)
  rw [log_div hr.ne' ha.ne'] at h₁
  rw [log_div hq.ne' hb.ne'] at h₂
  have he : d * (r / radius d - 1) + 2 * ((1-r) / (1-radius d) - 1) = 0 := by
    rw [gap hd, radius]
    field_simp
    ring
  unfold cost
  change (log 4 - 2*log (1-radius d))/d - log (radius d) ≤
    (log 4 - 2*log (1-r))/d - log r
  apply le_of_mul_le_mul_left _ hd
  rw [mul_sub,mul_div_cancel₀ _ hd.ne',mul_sub d (_ / d),mul_div_cancel₀ _ hd.ne']
  linarith [mul_le_mul_of_nonneg_left h₁ hd.le]

theorem optimized (hR : Factor R) :
    ChebValue.value I ≤ H R +
      (2*log ((R.natDegree:ℝ)+2)/R.natDegree + log (1+2/(R.natDegree:ℝ))) := by
  rw [← cost_eq hR]
  exact sharp hR (pos (ChebOrbit.pos hR)) (lt (ChebOrbit.pos hR))

theorem bound (hR : Factor R) :
    ChebValue.value I ≤ H R + (2 * log ((R.natDegree:ℝ)+2) + 2)/R.natDegree := by
  have hd := ChebOrbit.pos hR
  have hl := log_le_sub_one_of_pos (by positivity : 0 < 1 + 2/(R.natDegree:ℝ))
  rw [add_sub_cancel_left] at hl
  rw [add_div]
  exact (optimized hR).trans (add_le_add le_rfl (add_le_add le_rfl hl))

#print axioms RadialSharp.control
#print axioms RadialSharp.sharp
#print axioms RadialSharp.optimal
#print axioms RadialSharp.optimized
#print axioms RadialSharp.bound
end RadialSharp

