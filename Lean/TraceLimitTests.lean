import TraceAttainment
import TraceEventual
import TraceEmpirical

/-! Empirical rows pass every fixed test eventually. A finite logarithmic
cutoff has at most linear growth even for a polynomial with repeated roots. -/
noncomputable section
open MeasureTheory Real Filter TraceNormalize TraceRoots TraceRate TraceEventual
open scoped Topology Classical
namespace TraceLimit

def test (p : P) (k : ℕ) (x : ℝ) := log (max (exp (-(k:ℝ))) ‖Polynomial.aeval (x:ℂ) p‖)

lemma cont (p : P) (k : ℕ) : Continuous (test p k) :=
  (continuous_const.max (p.continuous_aeval.comp Complex.continuous_ofReal).norm).log
    fun _ => (lt_max_of_lt_left (exp_pos _)).ne'

lemma log_sum (S : Multiset ℂ) (x : ℝ) (hx : 0 ≤ x) :
    (S.map fun w => log ‖(x:ℂ)-w‖).sum ≤
      (S.card:ℝ)*x + (S.map fun w => ‖w‖).sum := by
  induction S using Multiset.induction_on with
  | empty => simp
  | @cons a S ih =>
    simp only [Multiset.map_cons,Multiset.sum_cons,Multiset.card_cons,Nat.cast_add,Nat.cast_one]
    have hh := (log_le_self (norm_nonneg _)).trans (norm_sub_le (x:ℂ) a)
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hx] at hh
    linarith

lemma growth (p : P) (hp : p ≠ 0) (k : ℕ) :
    ∃ C : ℝ, ∀ x : ℝ, 0 ≤ x → |test p k x| ≤ C*(1+x) := by
  let S := p.aroots ℂ
  let B := |logLead p + (S.map fun w => ‖w‖).sum|
  let C := B + (S.card:ℝ) + k
  have hB : 0 ≤ B := abs_nonneg _
  have hC : 0 ≤ C := by unfold C; positivity
  refine ⟨C,fun x hx => ?_⟩
  have hk : (k:ℝ) ≤ C*(1+x) :=
    le_trans (by unfold C; linarith [Nat.cast_nonneg (α:=ℝ) S.card] : (k:ℝ) ≤ C)
      (le_mul_of_one_le_right hC (by linarith))
  apply abs_le.mpr
  constructor
  · refine (neg_le_neg hk).trans ?_
    simpa [test] using log_le_log (exp_pos (-(k:ℝ)))
      (le_max_left _ ‖Polynomial.aeval (x:ℂ) p‖)
  unfold test
  rcases le_or_gt ‖Polynomial.aeval (x:ℂ) p‖ (exp (-(k:ℝ))) with ht|ht
  · rw [max_eq_left ht,log_exp]; linarith [Nat.cast_nonneg (α:=ℝ) k]
  rw [max_eq_right ht.le]
  have hn : (x:ℂ) ∉ S := by
    intro h
    have hz := (Polynomial.mem_aroots.mp h).2
    rw [hz,norm_zero] at ht
    exact (exp_pos _).not_ge ht.le
  rw [fact_eval,(lead_log_multiset p hp (x:ℂ) S hn).2]
  have hb : logLead p + (S.map fun w => ‖w‖).sum ≤ B := le_abs_self _
  have hd : (S.card:ℝ) ≤ C := by unfold C; linarith [Nat.cast_nonneg (α:=ℝ) k]
  have hb' : B ≤ C := by unfold C; linarith [Nat.cast_nonneg (α:=ℝ) k, Nat.cast_nonneg (α:=ℝ) S.card]
  change logLead p + (S.map fun w => log ‖(x:ℂ)-w‖).sum ≤ C*(1+x)
  linarith [mul_le_mul_of_nonneg_right hd hx,log_sum S x hx]

theorem rows {R : ℕ → P} (hR : ∀ n, TraceExceptions.Target (R n))
    (hinj : Function.Injective R) :
    Rows (fun n => TraceEmpirical.law (R n) (hR n)) where
  nn n := TraceEmpirical.ae_nonneg (hR n)
  first n := TraceEmpirical.first (hR n)
  tests _ hp := (TraceEmpirical.eventual_test hR hinj hp).mono
    fun _ h => ⟨h.2.2,h.1,h.2.1⟩

lemma subrows {μ : ℕ → ProbabilityMeasure ℝ} (h : Rows μ)
    {u : ℕ → ℕ} (hu : StrictMono u) : Rows (μ ∘ u) where
  nn n := h.nn (u n)
  first n := h.first (u n)
  tests p hp := hu.tendsto_atTop.eventually (h.tests p hp)

#print axioms growth
#print axioms rows
end TraceLimit
