import RadialRepair

/-!
Degree-dependent radial regularization. The cost of all the arithmetic
tests and a square-root modulus of continuity has order log(d+1)/d.
-/
noncomputable section
open Filter Real TraceRoots TraceNormalize
open scoped Topology
namespace RadialScale

def radius (d : ℝ) := 1 - (1/(d+1))^2

lemma one_le {R : P} (hR : Factor R) : (1 : ℝ) ≤ R.natDegree := by
  have h : 0 < R.natDegree := by exact_mod_cast ChebOrbit.pos hR
  exact_mod_cast Nat.succ_le_of_lt h

variable {d : ℝ}

lemma lower (hd : 1 ≤ d) : d/(d+1) ≤ radius d := by
  have h : 0 < d+1 := by linarith
  unfold radius
  field_simp
  linarith

lemma pos (hd : 1 ≤ d) : 0 < radius d := by
  have h : 0 < d := by linarith
  exact (div_pos h (by linarith)).trans_le (lower hd)

lemma lt (hd : 1 ≤ d) : radius d < 1 := by
  have h : 0 < d+1 := by linarith
  exact sub_lt_self _ (sq_pos_of_pos (one_div_pos.mpr h))

lemma neg_log (hd : 1 ≤ d) : -log (radius d) ≤ 1/d := by
  have h : 0 < d := by linarith
  have hp : 0 < d/(d+1) := by positivity
  rw [← log_inv]
  apply (log_le_sub_one_of_pos (inv_pos.mpr (pos hd))).trans
  rw [← one_div]
  refine (sub_le_sub_right (one_div_le_one_div_of_le hp (lower hd)) 1).trans ?_
  apply le_of_eq
  field_simp
  ring

lemma gap (hd : 1 ≤ d) : √(1-radius d) = 1/(d+1) := by
  have h : 0 < d+1 := by linarith
  rw [radius, sub_sub_cancel, sqrt_sq (one_div_pos.mpr h).le]

lemma log_gap (d : ℝ) : log (1-radius d) = -2*log (d+1) := by
  rw [radius, sub_sub_cancel, log_pow, one_div, log_inv]
  norm_num

theorem budget {R : P} (hR : Factor R) {C : ℝ} (hc : 0 ≤ C) :
    RadialRepair.cost (radius R.natDegree) R + C * √(1-radius R.natDegree) ≤
      (C + 4 + 4*log ((R.natDegree:ℝ)+1))/R.natDegree := by
  have hd := one_le hR
  have hp := ChebOrbit.pos hR
  have hlog : log 4 ≤ 3 := by
    linarith [log_le_sub_one_of_pos (show (0:ℝ) < 4 by norm_num)]
  rw [RadialRepair.cost, gap hd, log_gap, sub_eq_add_neg]
  have h₁ := div_le_div_of_nonneg_right
    (sub_le_sub_right hlog (2*(-2*log ((R.natDegree:ℝ)+1)))) hp.le
  have h₂ := mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le hp
    (show (R.natDegree:ℝ) ≤ (R.natDegree:ℝ) + 1 by linarith)) hc
  refine (add_le_add (add_le_add h₁ (neg_log hd)) h₂).trans_eq ?_
  ring

lemma tendsto_zero (C : ℝ) :
    Tendsto (fun d : ℝ => (C + 4 + 4*log (d+1))/d) atTop (𝓝 0) := by
  have h₁ : Tendsto (fun d : ℝ => d+1) atTop atTop :=
    tendsto_atTop_mono (fun d => le_add_of_nonneg_right zero_le_one) tendsto_id
  have h₂ : Tendsto (fun d : ℝ => log (d+1)/(d+1)) atTop (𝓝 0) :=
    isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp h₁
  have h₃ : Tendsto (fun d : ℝ => 1 + 1/d) atTop (𝓝 (1+0)) :=
    tendsto_const_nhds.add (tendsto_id.const_div_atTop 1)
  have h := (tendsto_id.const_div_atTop (C+4)).add ((h₂.mul h₃).const_mul 4)
  rw [zero_mul,mul_zero,zero_add] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with d hd
  dsimp
  field_simp

lemma tendsto_zero_nat (C : ℝ) :
    Tendsto (fun d : ℕ => (C + 4 + 4*log ((d:ℝ)+1))/d) atTop (𝓝 0) :=
  (tendsto_zero C).comp tendsto_natCast_atTop_atTop

#print axioms RadialScale.budget
#print axioms RadialScale.tendsto_zero
#print axioms RadialScale.tendsto_zero_nat
end RadialScale

