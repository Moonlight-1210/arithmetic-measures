import RadialControl

/-!
A finite exponential budget for resultants against exceptional
polynomials. Integrality forces the absolute resultant to be exactly
one whenever the budget is smaller than the contribution of a factor two.
-/

noncomputable section
open Real TraceRoots TraceNormalize ChebUnit SweepLimit SweepExceptional
open RadialObjective (res row)
open RadialRefund (rebate)
open RadialWeighted (eta eta_pos)
open SweepHeight (loss loss_nonneg)
open SweepTests (total total_nonneg)
open scoped Classical

namespace RadialUnit

variable {F : ℂ → ℂ} {C K : ℝ} {R p : P}

lemma choose (hc : 0 ≤ C) (hR : Factor R) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ RadialRefund.cost r R + C*(1-r) ≤
      (6+2*C)*exp (-(R.natDegree:ℝ)*rebate R/2) := by
  have hd := ChebOrbit.pos hR
  have hd' : (1:ℝ) ≤ R.natDegree := by exact_mod_cast Nat.succ_le_of_lt hR.degree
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
    rw [RadialEnergy.L,hg,log_div ht.ne' (by positivity),hu,RadialWeighted.log_four]
    ring
  have hm : RadialRefund.cost r R = 2*log (1+eta R)/R.natDegree + log (1+eta R) := by
    have hu : 0 ≤ log (1+eta R) := log_nonneg (le_add_of_nonneg_right ht.le)
    rw [RadialRefund.cost,he,add_div,mul_div_cancel_left₀ _ hd.ne',add_sub_cancel_left,
      max_eq_right (by positivity)]
    unfold r
    rw [log_inv,sub_neg_eq_add]
  have hl : log (1+eta R) ≤ eta R := by
    linarith [log_le_sub_one_of_pos (show 0 < 1+eta R by positivity)]
  have hu : 2*log (1+eta R) / R.natDegree ≤ 2*eta R :=
    (div_le_iff₀ hd).mpr ((mul_le_mul_of_nonneg_left hl (by norm_num : (0:ℝ) ≤ 2)).trans
      (le_mul_of_one_le_right (by positivity) hd'))
  have hb := mul_le_mul_of_nonneg_left (div_le_self ht.le (le_add_of_nonneg_right ht.le)) hc
  refine ⟨r,hr,hr1,le_trans (b:=(3+C)*eta R) ?_ ?_⟩
  · rw [hm,hg]
    linarith
  exact le_of_eq (by unfold eta; ring)

theorem finite (hF : Differentiable ℂ F) (hs : RadialControl.Strong F C)
    (hk : ChebExceptional.Ready F K) (hR : Factor R) (S : Finset P)
    (hp : ∀ p ∈ S, Low F p) (hne : R ∉ S) :
    ∑ p ∈ S, weight F K p * (res R p + loss R * total p / 8) ≤
      score F R - value F + (6+2*C)*exp (-(R.natDegree:ℝ)*rebate R/2) := by
  obtain ⟨r,hr,hr1,hu⟩ := choose hs.1 hR
  have he := SweepExceptional.total_slack hF hk (RadialRefund.feasible hR hr hr1) S hp
  refine le_trans ?_ (he.trans (by linarith [hs.2 R hR r hr hr1]))
  apply Finset.sum_le_sum
  intro p h
  apply mul_le_mul_of_nonneg_left _ (SweepExceptional.positive hF hk (hp p h)).2.le
  exact (le_add_of_nonneg_right (mul_nonneg (le_max_left _ _) (Nat.cast_nonneg _))).trans
    (RadialRefund.other hR (hp p h).factor (fun e => hne (e.symm ▸ h)) hr hr1)

theorem bound (hF : Differentiable ℂ F) (hs : RadialControl.Strong F C)
    (hk : ChebExceptional.Ready F K) (hR : Factor R) (hp : Low F p) (hne : R ≠ p) :
    weight F K p * res R p ≤
      score F R - value F + (6+2*C)*exp (-(R.natDegree:ℝ)*rebate R/2) := by
  have h := finite hF hs hk hR {p} (by simpa using hp) (by simpa using hne)
  rw [Finset.sum_singleton] at h
  exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (div_nonneg
    (mul_nonneg (loss_nonneg R) (total_nonneg p)) (by norm_num)))
    (SweepExceptional.positive hF hk hp).2.le).trans h

theorem unit (hF : Differentiable ℂ F) (hs : RadialControl.Strong F C)
    (hk : ChebExceptional.Ready F K) (hR : Factor R) (hp : Low F p) (hne : R ≠ p)
    (hlow : score F R ≤ value F)
    (hgap : (R.natDegree:ℝ)*(6+2*C)*exp (-(R.natDegree:ℝ)*rebate R/2) <
        weight F K p * log 2) :
    |Polynomial.resultant R p R.natDegree p.natDegree| = 1 := by
  let a : ℤ := Polynomial.resultant R p R.natDegree p.natDegree
  have hn : 1 ≤ |a| := Int.one_le_abs (ChebPair.resultant_log hR hp.factor hne).1
  change |a| = 1
  by_contra ha
  have ha' : (2:ℤ) ≤ |a| := by omega
  have hl : log 2 ≤ log |(a:ℝ)| := log_le_log (by norm_num) (by exact_mod_cast ha')
  have hd := ChebOrbit.pos hR
  have hb := bound hF hs hk hR hp hne
  change weight F K p * (log |(a:ℝ)| / R.natDegree) ≤ _ at hb
  rw [← mul_div_assoc,div_le_iff₀ hd] at hb
  linarith [mul_le_mul_of_nonneg_left hl (SweepExceptional.positive hF hk hp).2.le,
    mul_le_mul_of_nonneg_right hlow hd.le]

#print axioms RadialUnit.finite
#print axioms RadialUnit.bound
#print axioms RadialUnit.unit
end RadialUnit
