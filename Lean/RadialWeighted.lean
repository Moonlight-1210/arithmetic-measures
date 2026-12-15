import RadialExponential

/-!
Two radius choices for weighted scores with a linear modulus. The first
uses the discriminant, leading coefficient and mean defect. The second
depends only on the degree.
-/
noncomputable section
open Real TraceRoots TraceNormalize ChebUnit SweepLimit RadialRefund
namespace RadialWeighted

def Control (F : ℂ → ℂ) (C : ℝ) : Prop :=
  0 ≤ C ∧ ∀ R : P, Factor R → ∀ r : ℝ, 0 < r → r < 1 →
    value F ≤ score F R + cost r R + C*(1-r)

variable {F : ℂ → ℂ} {C : ℝ} {R : P}

lemma log_four : log 4 = 2*log 2 := by
  rw [show (4:ℝ) = 2^2 by norm_num,log_pow,Nat.cast_ofNat]

def eta (R : P) := 2 * exp (-(R.natDegree:ℝ) * rebate R / 2)

lemma eta_pos (R : P) : 0 < eta R := by unfold eta; positivity

theorem adaptive (h : Control F C) (hR : Factor R) :
    value F - score F R ≤
      2*log (1+eta R) / R.natDegree + log (1+eta R) + C*(eta R / (1+eta R)) := by
  have hd := ChebOrbit.pos hR
  have ht := eta_pos R
  let r := (1+eta R)⁻¹
  have hr : 0 < r := inv_pos.mpr (by positivity)
  have hr1 : r < 1 := inv_lt_one_of_one_lt₀ (lt_add_of_pos_right _ ht)
  have hg : 1-r = eta R/(1+eta R) := by
    unfold r
    field_simp
    ring
  have he : RadialEnergy.L r = R.natDegree * rebate R + 2*log (1+eta R) := by
    have hu : log (eta R) = log 2 - R.natDegree * rebate R / 2 := by
      rw [eta,log_mul (by norm_num) (exp_pos _).ne',log_exp]
      ring
    rw [RadialEnergy.L,hg,log_div ht.ne' (by positivity),hu,log_four]
    ring
  have hc : cost r R = 2*log (1+eta R)/R.natDegree + log (1+eta R) := by
    have hu : 0 ≤ log (1+eta R) := log_nonneg (le_add_of_nonneg_right ht.le)
    rw [cost,he,add_div,mul_div_cancel_left₀ _ hd.ne',add_sub_cancel_left,
      max_eq_right (by positivity)]
    unfold r
    rw [log_inv,sub_neg_eq_add]
  have hb := h.2 R hR r hr hr1
  rw [hc,hg] at hb
  linarith

theorem strong (h : Control F C) (hR : Factor R) :
    value F - score F R ≤ (6+2*C) * exp (-(R.natDegree:ℝ) * rebate R / 2) := by
  have hd := ChebOrbit.pos hR
  have h₁ : (1:ℝ) ≤ R.natDegree := by exact_mod_cast Nat.succ_le_of_lt hR.degree
  have ht := eta_pos R
  have hl : log (1+eta R) ≤ eta R := by
    linarith [log_le_sub_one_of_pos (show 0 < 1+eta R by positivity)]
  have hu : 2*log (1+eta R) / R.natDegree ≤ 2*eta R :=
    (div_le_iff₀ hd).mpr ((mul_le_mul_of_nonneg_left hl (by norm_num : (0:ℝ) ≤ 2)).trans
      (le_mul_of_one_le_right (by positivity) h₁))
  have hc := mul_le_mul_of_nonneg_left (div_le_self ht.le (le_add_of_nonneg_right ht.le)) h.1
  have hv : value F - score F R ≤ (3+C)*eta R := by
    linarith [adaptive h hR]
  exact hv.trans_eq (by unfold eta; ring)

theorem exponential (h : Control F C) (hR : Factor R) :
    value F - score F R ≤ (8+2*C) * exp (-(R.natDegree:ℝ) * rebate R / 2) :=
  (strong h hR).trans (mul_le_mul_of_nonneg_right (by linarith) (exp_pos _).le)

theorem degree (h : Control F C) (hR : Factor R) :
    value F - score F R ≤
      (2 * log ((R.natDegree:ℝ)+2) + 2+2*C)/R.natDegree := by
  let d := (R.natDegree : ℝ)
  have hd : 0 < d := ChebOrbit.pos hR
  let r := d/(d+2)
  have hr : 0 < r := by unfold r; positivity
  have hr1 : r < 1 := (div_lt_one (by positivity : 0 < d+2)).mpr (by linarith)
  have hg : 1-r = 2/(d+2) := by
    unfold r
    field_simp
    ring
  have hl : -log r ≤ 2/d := by
    rw [← log_inv]
    apply (log_le_sub_one_of_pos (inv_pos.mpr hr)).trans
    unfold r
    rw [inv_div]
    exact le_of_eq (by field_simp; ring)
  have hc : C*(1-r) ≤ 2*C/d := by
    rw [hg,mul_comm (2:ℝ) C,mul_div_assoc]
    exact mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_left (by norm_num) hd (by linarith)) h.1
  have he : RadialEnergy.L r = 2*log (d+2) := by
    rw [RadialEnergy.L,log_four,hg,log_div (by norm_num) (by positivity)]
    ring
  have ht := cost_le hR hr hr1
  change cost r R ≤ RadialEnergy.L r/d - log r at ht
  rw [he] at ht
  change value F - score F R ≤ (2*log (d+2)+2+2*C)/d
  rw [add_div,add_div]
  linarith [h.2 R hR r hr hr1]

#print axioms adaptive
#print axioms strong
#print axioms exponential
#print axioms RadialWeighted.degree
end RadialWeighted
