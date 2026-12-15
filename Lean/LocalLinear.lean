import RadialUnit

/-!
Logarithmic resultant bounds in the degree window. The finite inequality
keeps the part of the diagonal correction already paid by the selected
exceptional tests, as well as the discriminant refund.
-/

noncomputable section
open Real Polynomial TraceRoots TraceNormalize ChebUnit SweepLimit SweepExceptional
open SweepHeight (loss loss_nonneg)
open SweepTests (total total_nonneg)
open RadialRefund (rebate)
open scoped Classical

namespace LocalLinear

variable {F : ℂ → ℂ} {C K : ℝ} {R p : P}

lemma choose (hc : 0 ≤ C) (hR : Factor R) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ RadialEnergy.L r = 2*log ((R.natDegree:ℝ)+2) ∧
      (R.natDegree:ℝ) * (-log r + C*(1-r)) ≤ 2+2*C := by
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
  have hu : C*(1-r) ≤ 2*C/d := by
    rw [hg,mul_comm (2:ℝ) C,mul_div_assoc]
    exact mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_left (by norm_num) hd (by linarith)) hc
  refine ⟨r,hr,hr1,?_,?_⟩
  · change RadialEnergy.L r = 2*log (d+2)
    rw [RadialEnergy.L,RadialWeighted.log_four,hg,log_div (by norm_num) (by positivity)]
    ring
  rw [mul_comm,← le_div_iff₀ hd,add_div]
  exact add_le_add hl hu

theorem finite (hF : Differentiable ℂ F) (hs : RadialControl.Strong F C)
    (hk : ChebExceptional.Ready F K) (hR : Factor R) (S : Finset P)
    (hp : ∀ p ∈ S, Low F p) (hne : R ∉ S) :
    ∑ p ∈ S, weight F K p * (log |((resultant R p R.natDegree p.natDegree : ℤ) : ℝ)| +
      (R.natDegree:ℝ) * loss R * total p / 8) ≤
      (R.natDegree:ℝ) * (score F R - value F) +
      (1 - ∑ p ∈ S, weight F K p * p.natDegree) *
        max 0 (2*log ((R.natDegree:ℝ)+2) - R.natDegree * rebate R) + 2 + 2*C := by
  obtain ⟨r,hr,hr1,he,hu⟩ := choose hs.1 hR
  have hd := ChebOrbit.pos hR
  let m := max 0 (RadialEnergy.L r / R.natDegree - rebate R)
  have hh : ∑ p ∈ S, weight F K p *
      (RadialObjective.res R p + loss R * total p / 8 + m * p.natDegree) ≤
      score F R - value F + m + (-log r + C*(1-r)) := by
    have h := SweepExceptional.total_slack hF hk (RadialRefund.feasible hR hr hr1) S hp
    have ha := hs.2 R hR r hr hr1
    change _ ≤ score F R + (m - log r) + C*(1-r) at ha
    refine le_trans ?_ (h.trans (by linarith))
    apply Finset.sum_le_sum
    intro p hmem
    exact mul_le_mul_of_nonneg_left
      (RadialRefund.other hR (hp p hmem).factor (fun e => hne (e.symm ▸ hmem)) hr hr1)
      (SweepExceptional.positive hF hk (hp p hmem)).2.le
  have hm : (R.natDegree:ℝ) * m =
      max 0 (2*log ((R.natDegree:ℝ)+2) - R.natDegree * rebate R) := by
    unfold m
    rw [mul_max_of_nonneg _ _ hd.le, mul_zero, mul_sub, mul_div_cancel₀ _ hd.ne', he]
  have hs' := mul_le_mul_of_nonneg_left hh hd.le
  rw [Finset.mul_sum] at hs'
  have hterm (p : P) :
      (R.natDegree:ℝ) * (weight F K p *
        (RadialObjective.res R p + loss R * total p / 8 + m * p.natDegree)) =
      weight F K p * (log |((resultant R p R.natDegree p.natDegree : ℤ) : ℝ)| +
        (R.natDegree:ℝ) * loss R * total p / 8) +
      weight F K p * p.natDegree * (R.natDegree * m) := by
    unfold RadialObjective.res
    field_simp
  simp_rw [hterm] at hs'
  rw [Finset.sum_add_distrib, ← Finset.sum_mul] at hs'
  rw [← hm]
  linarith

lemma explicit (hF : Differentiable ℂ F) (hs : RadialControl.Strong F C)
    (hk : ChebExceptional.Ready F K) (hR : Factor R) (hp : Low F p) (hne : R ≠ p) :
    weight F K p * log |((resultant R p R.natDegree p.natDegree : ℤ) : ℝ)| ≤
      (R.natDegree:ℝ) * (score F R - value F) + 2*log ((R.natDegree:ℝ)+2) + 2 + 2*C := by
  have hh := finite hF hs hk hR {p} (by simpa using hp) (by simpa using hne)
  rw [Finset.sum_singleton,Finset.sum_singleton] at hh
  have hw := (SweepExceptional.positive hF hk hp).2
  have hd := ChebOrbit.pos hR
  have hl := loss_nonneg R
  have ht := total_nonneg p
  have hn := log_nonneg (show (1:ℝ) ≤ (R.natDegree:ℝ)+2 by linarith)
  refine le_trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right ?_) hw.le)
    (hh.trans ?_)
  · positivity
  · have hx : (1 - weight F K p * p.natDegree) *
        max 0 (2*log ((R.natDegree:ℝ)+2) - R.natDegree * rebate R) ≤
        2*log ((R.natDegree:ℝ)+2) := by
      apply (mul_le_of_le_one_left (le_max_left _ _)
        (sub_le_self _ (mul_nonneg hw.le (Nat.cast_nonneg _)))).trans
      exact max_le (mul_nonneg (by norm_num) hn)
        (sub_le_self _ (mul_nonneg hd.le (RadialRefund.rebate_nonneg hR)))
    linarith

theorem bound (hF : Differentiable ℂ F) (hp : Low F p) :
    ∃ C A : ℝ, 0 < C ∧ 0 < A ∧ ∀ R : P, Factor R → R ≠ p →
      log |((resultant R p R.natDegree p.natDegree : ℤ) : ℝ)| ≤ C *
        ((R.natDegree:ℝ) * (score F R - value F) + A * log ((R.natDegree:ℝ)+2)) := by
  obtain ⟨C,hs⟩ := RadialControl.strong hF
  obtain ⟨K,hk⟩ := ChebExceptional.ready hF
  have hw := (SweepExceptional.positive hF hk hp).2
  have hc := hs.1
  have h₂ := log_pos (show (1:ℝ) < 2 by norm_num)
  refine ⟨(weight F K p)⁻¹,2+(2+2*C)/log 2,by positivity,by positivity,?_⟩
  intro R hR hne
  rw [le_inv_mul_iff₀ hw]
  apply (explicit hF hs hk hR hp hne).trans
  have hl : log 2 ≤ log ((R.natDegree:ℝ)+2) :=
    log_le_log (by norm_num) (by linarith [ChebOrbit.pos hR])
  have hv := mul_le_mul_of_nonneg_left hl
    (show 0 ≤ (2+2*C) / log 2 by positivity)
  rw [div_mul_cancel₀ _ h₂.ne'] at hv
  linarith

theorem window (hF : Differentiable ℂ F) (hp : Low F p) :
    ∃ C : ℝ, 0 < C ∧ ∀ R : P, Factor R → R ≠ p →
      score F R ≤ value F + log ((R.natDegree:ℝ)+2) / R.natDegree →
      log |((resultant R p R.natDegree p.natDegree : ℤ) : ℝ)| ≤ C * log ((R.natDegree:ℝ)+2) := by
  obtain ⟨C,A,hC,hA,h⟩ := bound hF hp
  refine ⟨C*(1+A),by positivity,?_⟩
  intro R hR hne hh
  have hv := (le_div_iff₀ (ChebOrbit.pos hR)).mp (sub_le_iff_le_add'.mpr hh)
  apply (h R hR hne).trans
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (by linarith) hC.le

#print axioms finite
#print axioms explicit
#print axioms bound
#print axioms window
end LocalLinear

