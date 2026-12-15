import LocalUnits

/-!
Unit resultants in a weighted window of width B/d above the threshold.
If the resultant is not a unit, the same window controls the normalized
discriminant, leading coefficient and radial defects through the rebate.
-/
noncomputable section
open Real Polynomial TraceRoots TraceNormalize ChebUnit SweepLimit SweepExceptional
open RadialRefund
namespace LocalWindow

variable {F : ℂ → ℂ} {p R : P} {C K B : ℝ}

lemma unit_of_budget (hF : Differentiable ℂ F) (hs : RadialControl.Strong F C)
    (hk : ChebExceptional.Ready F K) (hp : Low F p) (hR : Factor R) (hne : R ≠ p)
    (hu : (score F R - value F)*R.natDegree +
      (R.natDegree:ℝ)*exp (-(R.natDegree:ℝ)*rebate R/2)*(6+2*C) <
        weight F K p * log 2) :
    |resultant R p R.natDegree p.natDegree| = 1 := by
  let a : ℤ := resultant R p R.natDegree p.natDegree
  have hn : 1 ≤ |a| := Int.one_le_abs (ChebPair.resultant_log hR hp.factor hne).1
  change |a| = 1
  by_contra ha
  have ha' : (2:ℤ) ≤ |a| := by omega
  have hl : log 2 ≤ log |(a:ℝ)| := log_le_log (by norm_num) (by exact_mod_cast ha')
  have hb := RadialUnit.bound hF hs hk hR hp hne
  change weight F K p * (log |(a:ℝ)| / R.natDegree) ≤ _ at hb
  rw [← mul_div_assoc,div_le_iff₀ (ChebOrbit.pos hR)] at hb
  linarith [mul_le_mul_of_nonneg_left hl (SweepExceptional.positive hF hk hp).2.le]

theorem threshold (hF : Differentiable ℂ F) (hp : Low F p) :
    ∃ B : ℝ, 0 < B ∧ ∀ R : P, Factor R → R ≠ p →
      score F R ≤ value F + B / R.natDegree →
      (R.natDegree:ℝ) * exp (-(R.natDegree:ℝ)*rebate R/2) < B →
      |resultant R p R.natDegree p.natDegree| = 1 := by
  obtain ⟨C,hc⟩ := RadialControl.strong hF
  obtain ⟨K,hk⟩ := ChebExceptional.ready hF
  have hw := (SweepExceptional.positive hF hk hp).2
  have hl := log_pos (show (1:ℝ) < 2 by norm_num)
  have hn := hc.1
  let B := weight F K p * log 2 / (7+2*C)
  have he : B * (7+2*C) = weight F K p * log 2 :=
    div_mul_cancel₀ _ (by positivity)
  refine ⟨B,by unfold B; positivity,?_⟩
  intro R hR hne hlow hh
  apply unit_of_budget hF hc hk hp hR hne
  have hu := (le_div_iff₀ (ChebOrbit.pos hR)).mp (sub_le_iff_le_add'.mpr hlow)
  have hv := mul_lt_mul_of_pos_right hh (show 0 < 6+2*C by positivity)
  linarith

lemma invert (hR : Factor R) (hB : 0 < B)
    (hx : B ≤ (R.natDegree:ℝ) * exp (-(R.natDegree:ℝ)*rebate R/2)) :
    rebate R ≤ (2*log (R.natDegree:ℝ) - 2*log B) / R.natDegree := by
  have hd := ChebOrbit.pos hR
  have hl := log_le_log hB hx
  rw [log_mul hd.ne' (exp_pos _).ne',log_exp] at hl
  rw [le_div_iff₀ hd]
  linarith

theorem nonunit_exact (hF : Differentiable ℂ F) (hp : Low F p) :
    ∃ B : ℝ, 0 < B ∧ ∀ R : P, Factor R → R ≠ p →
      score F R ≤ value F + B / R.natDegree →
      |resultant R p R.natDegree p.natDegree| ≠ 1 →
      rebate R ≤ (2*log (R.natDegree:ℝ) - 2*log B) / R.natDegree := by
  obtain ⟨B,hB,h⟩ := threshold hF hp
  refine ⟨B,hB,?_⟩
  intro R hR hne hlow hu
  exact invert hR hB (le_of_not_gt fun he => hu (h R hR hne hlow he))

theorem nonunit (hF : Differentiable ℂ F) (hp : Low F p) :
    ∃ B C : ℝ, 0 < B ∧ 0 < C ∧ ∀ R : P, Factor R → R ≠ p →
      score F R ≤ value F + B / R.natDegree →
      |resultant R p R.natDegree p.natDegree| ≠ 1 →
      rebate R ≤ (2*log (R.natDegree:ℝ) + C) / R.natDegree := by
  obtain ⟨B,hB,h⟩ := nonunit_exact hF hp
  refine ⟨B,2*|log B|+1,hB,by positivity,?_⟩
  intro R hR hne hlow hu
  exact (h R hR hne hlow hu).trans (div_le_div_of_nonneg_right
    (by linarith [neg_le_abs (log B)]) (Nat.cast_nonneg _))

#print axioms unit_of_budget
#print axioms threshold
#print axioms nonunit_exact
#print axioms nonunit
end LocalWindow
