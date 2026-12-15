import LocalCountFour
import LocalPenalty

/-!
On the unweighted unit interval the same degree-height error controls
all 2-adic conjugates of local degree at most two, with no assumption
that the local field of definition is unramified.
-/
noncomputable section
open Real Polynomial TraceNormalize TraceRoots ChebUnit SweepHeight
open LocalDichotomy (tests)
open scoped Classical
namespace LocalPenaltyFour

lemma low (p : P) (h : p ∈ tests) : ChebExceptional.Low (fun _ => 0) p := by
  simp only [tests,Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with rfl|rfl|rfl|rfl
  · exact ChebLow.zero
  · exact ChebLow.one
  · exact ChebLow.half
  exact LocalFive.low

lemma simultaneous (S : Finset P) (hne : S.Nonempty)
    (hs : ∀ p ∈ S, ChebExceptional.Low (fun _ => 0) p) :
    ∃ A : ℝ, 0 < A ∧ ∀ R : P, Factor R → R ∉ S →
      (∑ p ∈ S, log |((resultant R p R.natDegree p.natDegree:ℤ):ℝ)|) ≤
        A * LocalPenalty.gap R := by
  choose! c hc h using fun p hp => LocalPenalty.individual (hs p hp)
  refine ⟨∑ p ∈ S, c p,Finset.sum_pos hc hne,?_⟩
  intro R hR hn
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun p hp => h p hp R hR (fun e => hn (e.symm ▸ hp))

theorem penalty :
    ∃ c : ℝ, 0 < c ∧ ∀ R : P, Factor R → 2 < R.natDegree →
      c * (LocalCountFour.k R:ℝ) ≤ LocalPenalty.gap R := by
  have hn : tests.Nonempty := ⟨X,by simp [tests]⟩
  obtain ⟨A,ha,h⟩ := simultaneous tests hn low
  have hl := log_pos (show (1:ℝ) < sqrt 2 by
    nlinarith [sq_sqrt (show (0:ℝ) ≤ 2 by norm_num),sqrt_nonneg 2])
  refine ⟨log (sqrt 2)/A,div_pos hl ha,?_⟩
  intro R hR hd
  have hne : R ∉ tests := fun ht => hd.not_ge (LocalDichotomy.low R ht).2
  rw [div_mul_eq_mul_div,div_le_iff₀ ha,mul_comm (log _),mul_comm _ A]
  exact (LocalCountFour.bound hR hd).trans (h R hR hne)

theorem logarithmic :
    ∃ C : ℝ, 0 < C ∧ ∀ R : P, Factor R → 2 < R.natDegree →
      H R ≤ ChebValue.value I + log ((R.natDegree:ℝ)+2) / R.natDegree →
      (LocalCountFour.k R:ℝ) ≤ C * log ((R.natDegree:ℝ)+2) := by
  obtain ⟨c,hc,h⟩ := penalty
  have ht := log_pos (show (1:ℝ) < 2 by norm_num)
  refine ⟨(3+2/log 2)/c,by positivity,?_⟩
  intro R hR hd he
  have hu := (le_div_iff₀ (ChebOrbit.pos hR)).mp (sub_le_iff_le_add'.mpr he)
  have hl : log 2 ≤ log ((R.natDegree:ℝ)+2) :=
    log_le_log (by norm_num) (by linarith [ChebOrbit.pos hR])
  have hv := mul_le_mul_of_nonneg_left hl (show 0 ≤ 2/log 2 by positivity)
  rw [div_mul_cancel₀ _ ht.ne'] at hv
  rw [div_mul_eq_mul_div,le_div_iff₀ hc]
  have hh := h R hR hd
  unfold LocalPenalty.gap LocalPenalty.error at hh
  linarith [hh.trans (add_le_add le_rfl (min_le_left _ _))]

#print axioms LocalPenaltyFour.simultaneous
#print axioms LocalPenaltyFour.penalty
#print axioms LocalPenaltyFour.logarithmic
end LocalPenaltyFour

