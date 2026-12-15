import LocalScreen
import LocalWindow
import LocalScarcity
import LocalLimit
import LocalUnramified

/-!
An arithmetic alternative at distance O(1/d) above the threshold.
A fixed list of exceptional polynomials either gives unit resultants
simultaneously or bounds the log discriminant by 2d log d + O(d).
For the zero field four particular tests give a binary local criterion.
-/
noncomputable section
open Real Polynomial TraceNormalize TraceRoots ChebUnit SweepHeight SweepLimit
open LocalScreen RadialRefund
open scoped Classical
namespace LocalDichotomy

variable {F : ℂ → ℂ} {R : P}

def short (B : ℝ) (R : P) : Prop :=
  rebate R ≤ (2 * log (R.natDegree:ℝ) - 2 * log B) / R.natDegree

theorem finite (hF : Differentiable ℂ F) (S : Finset P)
    (hp : ∀ p ∈ S, SweepExceptional.Low F p) :
    ∃ B : ℝ, 0 < B ∧ ∀ R : P, Factor R → R ∉ S →
      score F R ≤ value F + B / R.natDegree →
      (R.natDegree:ℝ) * exp (-(R.natDegree:ℝ)*rebate R/2) < B →
      ∀ p ∈ S, passes R p := by
  induction S using Finset.induction_on with
  | empty => exact ⟨1,one_pos,by simp⟩
  | @insert p S _ ih =>
    obtain ⟨A,ha,hs⟩ := ih (fun q hq => hp q (Finset.mem_insert_of_mem hq))
    obtain ⟨B,hb,ht⟩ := LocalWindow.threshold hF (hp p (Finset.mem_insert_self _ _))
    refine ⟨min A B, lt_min ha hb, ?_⟩
    intro R hR hn he hx q hq
    rw [Finset.mem_insert, not_or] at hn
    rw [lt_min_iff] at hx
    rcases Finset.mem_insert.mp hq with rfl|hq
    · exact ht R hR hn.1 (he.trans (add_le_add le_rfl (div_le_div_of_nonneg_right
        (min_le_right _ _) (Nat.cast_nonneg _)))) hx.2
    exact hs R hR hn.2 (he.trans (add_le_add le_rfl (div_le_div_of_nonneg_right
      (min_le_left _ _) (Nat.cast_nonneg _)))) hx.1 q hq

theorem alternative (hF : Differentiable ℂ F) (S : Finset P)
    (hp : ∀ p ∈ S, SweepExceptional.Low F p) :
    ∃ B : ℝ, 0 < B ∧ ∀ R : P, Factor R → R ∉ S →
      score F R ≤ value F + B / R.natDegree →
      short B R ∨ ∀ p ∈ S, passes R p := by
  obtain ⟨B,hb,ht⟩ := finite hF S hp
  refine ⟨B,hb,?_⟩
  intro R hR hn he
  by_cases h : (R.natDegree:ℝ) * exp (-(R.natDegree:ℝ)*rebate R/2) < B
  · exact Or.inr (ht R hR hn he h)
  exact Or.inl (LocalWindow.invert hR hb (le_of_not_gt h))

def tests : Finset P := {X, X-1, C 2*X-1, LocalFive.q}

lemma low (p : P) (h : p ∈ tests) :
    SweepExceptional.Low (fun _ => 0) p ∧ p.natDegree ≤ 2 := by
  simp only [tests,Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with rfl|rfl|rfl|rfl
  · exact ⟨RadialAnchors.low ChebLow.zero, by simp⟩
  · exact ⟨RadialAnchors.low ChebLow.one, degree_one.trans_le (by decide)⟩
  · exact ⟨RadialAnchors.low ChebLow.half, degree_half.trans_le (by decide)⟩
  · exact ⟨RadialAnchors.low LocalFive.low, LocalFive.degree.le⟩

theorem binary :
    ∃ B : ℝ, 0 < B ∧ ∀ R : P, Factor R → 2 < R.natDegree →
    H R ≤ ChebValue.value I + B / R.natDegree →
    short B R ∨ (units R ∧ clean R) := by
  obtain ⟨B,hb,ht⟩ := alternative (differentiable_const (0:ℂ)) tests
    (fun p h => (low p h).1)
  refine ⟨B,hb,?_⟩
  intro R hR hd he
  have hn : R ∉ tests := fun h => hd.not_ge (low R h).2
  have hh := ht R hR hn
  rw [SweepClassical.score_zero,value_zero] at hh
  rcases hh he with h|h
  · exact Or.inl h
  have hu : units R := ⟨h _ (by simp [tests]),h _ (by simp [tests]),
    h _ (by simp [tests]),h _ (by simp [tests])⟩
  exact Or.inr ⟨hu,reduction hR hd hu⟩

#print axioms finite
#print axioms alternative
#print axioms binary
end LocalDichotomy
