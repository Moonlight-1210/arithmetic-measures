import TraceChain

/-! A finite dyadic argument for an arbitrary truncation error and
energy. Only a retained-list estimate and a lower bound on the degree
at each visible scale enter the argument. -/
noncomputable section
open Real Finset TraceRoots TraceBridge TraceChain
open scoped Classical

namespace ChebDyadic
variable {A : Finset P} {a : P → ℝ} {C K E s e : ℝ}

lemma coefficient_error {R : ℝ} (ha : ∀ p ∈ A, 0 < a p)
    (he : e ≤ exp (-2*R)) (p : P) (hp : p ∈ keep A a R) :
    e ≤ (a p)^2 := by
  obtain ⟨hi,ht⟩ := mem_filter.mp hp
  have hu := pow_le_pow_left₀ (exp_pos _).le (t_scale (ha p hi)) 2
  rw [sq,← Real.exp_add] at hu
  exact he.trans ((Real.exp_le_exp.mpr (by linarith)).trans hu)

/-- A single error threshold pays for every scale from s to s*2^n. -/
theorem quantitative (ha : ∀ p ∈ A, 0 < a p)
    (hK : 0 ≤ K) (hC : 0 ≤ C) (hE : 0 ≤ E) (hs : 100000 ≤ s)
    (hc : C ≤ s) (hpos : 1 ≤ s*E) (n : ℕ) (he : e ≤ exp (-2*(s*2^n)))
    (hweight : ∀ B ⊆ A, (∀ p ∈ B, e ≤ (a p)^2) →
      (∑ p ∈ B, (p.natDegree:ℝ)/(4*t a p+2))*E ≤ 2*(1+C)+1)
    (hdegree : ∀ u : ℝ, 100000 ≤ u → C ≤ u → 1 ≤ u*E → e ≤ exp (-u) →
      u ≤ K*((D (keep A a u):ℝ)+1)) :
    (n:ℝ)*E ≤ 144*K*(2*(1+C)+1+E) := by
  let R := s*2^n
  let B := keep A a R
  have hw : LogBudget.weight B (t' a) d * E ≤ 2*(1+C)+1 :=
    hweight B (keep_sub _ _ _) (coefficient_error ha he)
  have hs' : 0 ≤ s := hC.trans hc
  have hv (j : ℕ) (hj : j ∈ range n) : LogBudget.Visible
      (6*s*2^j) (LogBudget.size B (t' a) d (6*s*2^j)) (6*K) := by
    left
    have h₁ : s ≤ s*2^j := le_mul_of_one_le_right hs' (one_le_pow₀ (by norm_num))
    have h₂ : s*2^j ≤ R := mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (by norm_num) (mem_range.mp hj).le) hs'
    have h₃ : e ≤ exp (-(s*2^j)) :=
      he.trans (Real.exp_le_exp.mpr (show -2*R ≤ -(s*2^j) by linarith))
    have h₄ := hdegree _ (hs.trans h₁) (hc.trans h₁)
      (hpos.trans (mul_le_mul_of_nonneg_right h₁ hE)) h₃
    have h₅ := mul_le_mul_of_nonneg_left (size_le a A (show 1 ≤ s*2^j by linarith) h₂) hK
    rw [mul_assoc]
    unfold B
    linarith
  have ht (p : P) (_ : p ∈ B) : 0 < t' a p := by unfold t'; linarith [t_nonneg a p]
  have hn := LogBudget.dyadic B (t' a) d ht (fun p _ => d_nonneg p)
    n (6*s) (6*K) (by linarith) (by positivity) hv
  linarith [mul_le_mul_of_nonneg_right hn hE,mul_le_mul_of_nonneg_left hw hK]

/-- If the initial scale is at least the number of tested scales, the
small-energy case costs at most one, independently of all constants. -/
theorem unconditional (ha : ∀ p ∈ A, 0 < a p)
    (hK : 0 ≤ K) (hC : 0 ≤ C) (hE : 0 ≤ E) (hs : 100000 ≤ s)
    (hc : C ≤ s) (n : ℕ) (hn : (n:ℝ) ≤ s) (he : e ≤ exp (-2*(s*2^n)))
    (hweight : ∀ B ⊆ A, (∀ p ∈ B, e ≤ (a p)^2) →
      (∑ p ∈ B, (p.natDegree:ℝ)/(4*t a p+2))*E ≤ 2*(1+C)+1)
    (hdegree : ∀ u : ℝ, 100000 ≤ u → C ≤ u → 1 ≤ u*E → e ≤ exp (-u) →
      u ≤ K*((D (keep A a u):ℝ)+1)) :
    (n:ℝ)*E ≤ 1+144*K*(2*(1+C)+1+E) := by
  rcases le_total 1 (s*E) with hpos | hsmall
  · exact (quantitative ha hK hC hE hs hc hpos n he hweight hdegree).trans
      (le_add_of_nonneg_left zero_le_one)
  exact ((mul_le_mul_of_nonneg_right hn hE).trans hsmall).trans
    (le_add_of_nonneg_right (by positivity))

#print axioms quantitative
#print axioms unconditional
end ChebDyadic
