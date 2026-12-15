import RadialUnit

/-! An exceptional test with an off-interval conjugate controls the
average defect. A fixed amount of total defect forces an upper bound
of order log(d)/d on the discriminant rebate, even slightly above the
variational threshold. -/
noncomputable section
open Real TraceRoots TraceNormalize ChebUnit SweepLimit SweepBase SweepHeight
open SweepExceptional (Low weight)
open SweepTests (total)
open RadialRefund (rebate)
open scoped Classical
namespace LocalDefect

variable {F : ℂ → ℂ} {p : P} {ε : ℝ}

theorem budget (hF : Differentiable ℂ F) (hp : Low F p) (ht : 0 < total p) :
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∀ R : P, Factor R → R ≠ p →
      A * loss R ≤ score F R - value F + B * exp (-(R.natDegree:ℝ)*rebate R/2) := by
  obtain ⟨C,hc⟩ := RadialControl.strong hF
  obtain ⟨K,hk⟩ := ChebExceptional.ready hF
  have hw := (SweepExceptional.positive hF hk hp).2
  have hn := hc.1
  refine ⟨weight F K p * total p / 8, 6+2*C, by positivity, by positivity, ?_⟩
  intro R hR hne
  have hh := RadialUnit.finite hF hc hk hR {p} (by simpa using hp) (by simpa using hne)
  rw [Finset.sum_singleton] at hh
  have hr : 0 ≤ RadialObjective.res R p := by
    apply div_nonneg (log_nonneg _) (Nat.cast_nonneg _)
    exact_mod_cast Int.one_le_abs (ChebPair.resultant_log hR hp.factor hne).1
  linarith [mul_nonneg hw.le hr]

theorem exponential (hF : Differentiable ℂ F) (hp : Low F p) (ht : 0 < total p) :
    ∃ B : ℝ, 0 < B ∧ ∀ R : P, Factor R → R ≠ p → score F R ≤ value F →
      loss R ≤ B * exp (-(R.natDegree:ℝ)*rebate R/2) := by
  obtain ⟨A,B,ha,hb,h⟩ := budget hF hp ht
  refine ⟨B/A, by positivity, ?_⟩
  intro R hR hne hlo
  rw [div_mul_eq_mul_div, le_div_iff₀ ha]
  linarith [h R hR hne]

theorem total_bound (hF : Differentiable ℂ F) (hp : Low F p) (ht : 0 < total p)
    (hε : 0 < ε) :
    ∃ D C : ℝ, 0 < D ∧ 0 < C ∧ ∀ R : P, Factor R → R ≠ p →
      score F R ≤ value F + D / R.natDegree → ε ≤ ∑ z ∈ rootsOf R, defect z →
      rebate R ≤ (2*log (R.natDegree:ℝ) + C) / R.natDegree := by
  obtain ⟨A,B,ha,hb,h⟩ := budget hF hp ht
  let D := A * ε / 2
  have hd : 0 < D := by unfold D; positivity
  refine ⟨D, max 1 (2*(log B - log D)), hd, lt_max_of_lt_left one_pos, ?_⟩
  intro R hR hne hs he
  have hn := ChebOrbit.pos hR
  have hu : 2 * (D / R.natDegree) ≤ A * loss R := by
    rw [loss, ← mul_div_assoc A, ← mul_div_assoc 2]
    apply div_le_div_of_nonneg_right _ hn.le
    unfold D
    linarith [mul_le_mul_of_nonneg_left he ha.le]
  have hl : D / R.natDegree ≤ B * exp (-(R.natDegree:ℝ)*rebate R/2) := by
    linarith [h R hR hne]
  have hr := Real.log_le_log (div_pos hd hn) hl
  rw [Real.log_div hd.ne' hn.ne', Real.log_mul hb.ne' (exp_pos _).ne', Real.log_exp] at hr
  rw [le_div_iff₀ hn]
  linarith [le_max_right 1 (2*(log B - log D))]

theorem outlier (hF : Differentiable ℂ F) (hp : Low F p) (ht : 0 < total p)
    (hε : 0 < ε) :
    ∃ D C : ℝ, 0 < D ∧ 0 < C ∧ ∀ R : P, Factor R → R ≠ p →
      score F R ≤ value F + D / R.natDegree → ∀ z ∈ rootsOf R, ε ≤ defect z →
      rebate R ≤ (2*log (R.natDegree:ℝ) + C) / R.natDegree := by
  obtain ⟨D,C,hd,hc,h⟩ := total_bound hF hp ht hε
  refine ⟨D,C,hd,hc,?_⟩
  intro R hR hne hs z hz he
  exact h R hR hne hs (he.trans (Finset.single_le_sum (fun w _ => defect_nonneg w) hz))

#print axioms budget
#print axioms exponential
#print axioms total_bound
#print axioms outlier
end LocalDefect
