import LocalCountTwo
import LocalLinear

/-!
On the ordinary unit interval every rational conjugate at 2 incurs
a fixed positive cost in the degree times the Green height, up to
the smaller of the two correction terms.
-/
noncomputable section
open Real Polynomial TraceNormalize TraceRoots ChebUnit SweepHeight SweepLimit
open LocalScreen RadialRefund
open scoped Classical
namespace LocalPenalty

def error (R : P) : ℝ := min (2*log ((R.natDegree:ℝ)+2) + 2)
  (6 * R.natDegree * exp (-(R.natDegree:ℝ) * rebate R / 2))

def gap (R : P) : ℝ := R.natDegree * (H R - ChebValue.value I) + error R

variable {R p : P}

lemma individual (hp : ChebExceptional.Low (fun _ => 0) p) :
    ∃ A : ℝ, 0 < A ∧ ∀ R : P, Factor R → R ≠ p →
      log |((resultant R p R.natDegree p.natDegree:ℤ):ℝ)| ≤ A * gap R := by
  have hF : Differentiable ℂ (fun _ : ℂ => (0:ℂ)) := differentiable_const _
  obtain ⟨K,hk⟩ := ChebExceptional.ready hF
  have hl := RadialAnchors.low hp
  have hw := (SweepExceptional.positive hF hk hl).2
  refine ⟨(SweepExceptional.weight (fun _ => 0) K p)⁻¹, inv_pos.mpr hw,?_⟩
  intro R hR hn
  have ha := LocalLinear.explicit hF RadialAnchors.control hk hR hl hn
  have hb := RadialUnit.bound hF RadialAnchors.control hk hR hl hn
  rw [SweepClassical.score_zero,value_zero] at ha
  rw [SweepClassical.score_zero,value_zero,RadialObjective.res,← mul_div_assoc,
    div_le_iff₀ (ChebOrbit.pos hR)] at hb
  rw [le_inv_mul_iff₀ hw,gap,error,← min_add_add_left,le_min_iff]
  constructor <;> linarith

theorem penalty :
    ∃ c : ℝ, 0 < c ∧ ∀ R : P, Factor R → 1 < R.natDegree →
      c * (LocalLayers.k R two:ℝ) ≤ R.natDegree * (H R - ChebValue.value I) + error R := by
  obtain ⟨A,ha,h₀⟩ := individual ChebLow.zero
  obtain ⟨B,hb,h₁⟩ := individual ChebLow.one
  obtain ⟨C,hc,h₂⟩ := individual ChebLow.half
  have ht := log_pos (show (1:ℝ) < 2 by norm_num)
  refine ⟨log 2 / (A+B+C),by positivity,?_⟩
  intro R hR hd
  have ne (p : P) (h : p.natDegree=1) : R ≠ p :=
    fun e => hd.ne (h.symm.trans (congrArg natDegree e.symm))
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity : 0 < A+B+C)]
  have hh := (LocalCountTwo.bound hR hd).trans
    (add_le_add (add_le_add (h₀ R hR (ne _ natDegree_X))
      (h₁ R hR (ne _ degree_one))) (h₂ R hR (ne _ degree_half)))
  unfold gap at hh
  linarith

theorem logarithmic :
    ∃ C : ℝ, 0 < C ∧ ∀ R : P, Factor R → 1 < R.natDegree →
      H R ≤ ChebValue.value I + log ((R.natDegree:ℝ)+2) / R.natDegree →
      (LocalLayers.k R two:ℝ) ≤ C * log ((R.natDegree:ℝ)+2) := by
  obtain ⟨c,hc,h⟩ := penalty
  have ht := log_pos (show (1:ℝ) < 2 by norm_num)
  refine ⟨(3+2/log 2)/c,by positivity,?_⟩
  intro R hR hd he
  have hu := (le_div_iff₀ (ChebOrbit.pos hR)).mp (sub_le_iff_le_add'.mpr he)
  have hl : log 2 ≤ log ((R.natDegree:ℝ)+2) :=
    log_le_log (by norm_num) (by linarith [ChebOrbit.pos hR])
  have hv := mul_le_mul_of_nonneg_left hl (show 0 ≤ 2/log 2 by positivity)
  rw [div_mul_cancel₀ _ ht.ne'] at hv
  rw [div_mul_eq_mul_div, le_div_iff₀ hc]
  have hh := h R hR hd
  unfold error at hh
  linarith [hh.trans (add_le_add le_rfl (min_le_left _ _))]

#print axioms individual
#print axioms penalty
#print axioms logarithmic
end LocalPenalty
