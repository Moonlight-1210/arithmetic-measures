import RadialRefund

/-!
An exponential estimate at the unweighted threshold. Choose the radius
so that the diagonal charge is exactly the available rebate. When that
radius would be nonpositive the claimed inequality is automatic.
-/
noncomputable section
open Real TraceRoots TraceNormalize SweepHeight ChebUnit ChebStability RadialRefund
namespace RadialExponential

variable {V h d a : ℝ} {R : P}

lemma optimize (hd : 0 < d)
    (hu : ∀ r : ℝ, 0 < r → r < 1 →
      V ≤ h + (max 0 (RadialEnergy.L r / d - a) - log r)) :
    1 - exp (h - V) ≤ 2 * exp (-d * a / 2) := by
  let r := 1 - 2 * exp (-d*a/2)
  have hr1 : r < 1 := sub_lt_self _ (by positivity)
  by_cases hr : 0 < r
  · have he : RadialEnergy.L r = d*a := by
      have hl : log 4 = 2 * log 2 := by
        rw [show (4:ℝ) = 2^2 by norm_num,log_pow,Nat.cast_ofNat]
      rw [RadialEnergy.L,hl,show 1-r = 2*exp (-d*a/2) by unfold r; ring,
        log_mul (by norm_num) (exp_pos _).ne',log_exp]
      ring
    have hv := hu r hr hr1
    rw [he,mul_div_cancel_left₀ _ hd.ne',sub_self,max_self] at hv
    have hs : r ≤ exp (h-V) := (log_le_iff_le_exp hr).mp (by linarith)
    unfold r at hs
    linarith
  have hs := le_of_not_gt hr
  unfold r at hs
  linarith [exp_pos (h-V)]

lemma invert (hd : 0 < d) (hh : h < V)
    (hu : 1 - exp (h-V) ≤ 2*exp (-d*a/2)) :
    d^2*a ≤ 2*d*log (2 / (1-exp (h-V))) := by
  have hx : 0 < 1 - exp (h-V) := sub_pos.mpr (exp_lt_one_iff.mpr (sub_neg.mpr hh))
  have hl := log_le_log hx hu
  rw [log_mul (by norm_num) (exp_pos _).ne',log_exp] at hl
  rw [log_div (by norm_num) hx.ne']
  linarith [mul_le_mul_of_nonneg_left hl hd.le]

theorem bound (hR : Factor R) :
    1 - exp (H R - ChebValue.value I) ≤ 2 * exp (-(R.natDegree:ℝ) * rebate R / 2) := by
  apply optimize (ChebOrbit.pos hR)
  intro r hr hr1
  have hF : Differentiable ℂ (fun _ : ℂ => (0:ℂ)) := differentiable_const _
  have h := ChebUnit.lower hF (RadialRefund.feasible hR hr hr1)
  simpa [objective,field,value_zero,cost] using h

theorem below (hR : Factor R) (hh : H R < ChebValue.value I) :
    log |(R.discr : ℝ)| + 2 * logLead R + (R.natDegree:ℝ)^2 * loss R^2 / 8 ≤
      2 * R.natDegree * log (2 / (1-exp (H R - ChebValue.value I))) := by
  have he := invert (ChebOrbit.pos hR) hh (bound hR)
  rwa [rebate,mul_add,mul_div_cancel₀ _ (pow_pos (ChebOrbit.pos hR) 2).ne',
    ← mul_div_assoc] at he

/-- A direct estimate of the additive shortfall, valid also at and
above the threshold. -/
theorem additive (hR : Factor R) :
    ChebValue.value I - H R ≤ 8 * exp (-(R.natDegree:ℝ) * rebate R / 2) := by
  have hu : ChebValue.value I ≤ log 4 := by
    have hh := ChebValue.interval_upper (show (0:ℝ) < 1 from zero_lt_one)
    rwa [sub_zero,one_div,log_inv,neg_neg] at hh
  have hp : exp (ChebValue.value I - H R) ≤ 4 :=
    (exp_le_exp.mpr ((sub_le_self _ (SweepHeight.nonneg hR)).trans hu)).trans_eq
      (exp_log (by norm_num))
  have he := mul_le_mul_of_nonneg_left (bound hR) (exp_pos (ChebValue.value I - H R)).le
  rw [mul_sub,mul_one,← exp_add,sub_add_sub_cancel,sub_self,exp_zero] at he
  linarith [add_one_le_exp (ChebValue.value I - H R),
    mul_le_mul_of_nonneg_right hp (exp_pos (-(R.natDegree:ℝ) * rebate R / 2)).le]

#print axioms RadialExponential.bound
#print axioms RadialExponential.below
#print axioms additive
end RadialExponential
