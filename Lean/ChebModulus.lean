import TraceRate

/-! Uniform double-logarithmic modulus for the shifted dyadic estimate.
The scale threshold absorbs the energy on the right-hand side, without
requiring an a priori upper bound for that energy. -/
noncomputable section
open Real

namespace ChebModulus

def start (K C : ℝ) := max (max 100000 C) (exp (576*K+3))

def threshold (K C : ℝ) := exp (-4 * (start K C)^2)

def bound (K C : ℝ) := 4*(1 + 288*K*(2*(1+C)+1))

variable {K C E δ : ℝ}

lemma threshold_pos (K C : ℝ) : 0 < threshold K C := exp_pos _

lemma bound_pos (hK : 0 ≤ K) (hC : 0 ≤ C) : 0 < bound K C := by
  unfold bound
  positivity

lemma start_lower (K C : ℝ) : 100000 ≤ start K C :=
  (le_max_left _ C).trans (le_max_left _ _)

lemma threshold_le_one (K C : ℝ) : threshold K C ≤ 1 :=
  exp_le_one_iff.mpr (by linarith [sq_nonneg (start K C)])

lemma choose_scale (hδ : 0 < δ) (hs : δ ≤ threshold K C) :
    ∃ s : ℝ, start K C ≤ s ∧ δ = exp (-4*s^2) ∧ log (1/δ) = 4*s^2 := by
  have h₁ := Real.log_le_log hδ hs
  rw [threshold,Real.log_exp] at h₁
  have hp : 0 ≤ -log δ := by linarith [sq_nonneg (start K C)]
  let s := √(-log δ)/2
  have he : 4*s^2 = -log δ := by
    unfold s
    linarith [Real.sq_sqrt hp]
  refine ⟨s,le_of_sq_le_sq (by linarith) (by unfold s; positivity),?_,?_⟩
  · rw [show -4*s^2 = log δ by linarith,Real.exp_log hδ]
  rw [one_div,Real.log_inv,he]

lemma loglog_pos (hδ : 0 < δ) (hs : δ ≤ threshold K C) :
    0 < log (log (1/δ)) := by
  obtain ⟨s,hs₀,_,he⟩ := choose_scale hδ hs
  rw [he]
  apply Real.log_pos
  have h : 1 < s := by linarith [start_lower K C]
  nlinarith

/-- The integer n both fits in the initial scale s and exceeds the
coefficient of E by enough to absorb the additive constant in log_upper. -/
lemma parameters (hδ : 0 < δ) (hs : δ ≤ threshold K C) :
    ∃ (s : ℝ) (n : ℕ), 100000 ≤ s ∧ C ≤ s ∧ (n:ℝ) ≤ s ∧
      δ ≤ exp (-2*(s*2^n))/2 ∧ log (log (1/δ)) ≤ 4*((n:ℝ)-288*K) := by
  obtain ⟨s,hstart,hδ',hlog⟩ := choose_scale hδ hs
  have hs₀ := (start_lower K C).trans hstart
  have hs₁ : 1 ≤ s := by linarith
  have hc : C ≤ s := ((le_max_right 100000 C).trans (le_max_left _ _)).trans hstart
  have hl : 576*K+3 ≤ log s := (le_log_iff_exp_le (one_pos.trans_le hs₁)).mpr
    ((le_max_right _ _).trans hstart)
  obtain ⟨n,hn,hln⟩ := TraceRate.choose_count hs₁
  refine ⟨s,n,hs₀,hc,?_,?_,?_⟩
  · exact (show (n:ℝ) ≤ 2^n by exact_mod_cast (Nat.lt_two_pow_self (n:=n)).le).trans hn
  · rw [hδ',le_div_iff₀ (by norm_num),mul_comm]
    exact TraceRate.absorb hs₁ hn
  rw [hlog]
  linarith [TraceRate.log_upper hs₁ hln]

theorem rate (hK : 0 ≤ K) (hC : 0 ≤ C) (hE : 0 ≤ E)
    (hδ : 0 < δ) (hs : δ ≤ threshold K C)
    (h : ∀ s : ℝ, 100000 ≤ s → C ≤ s → ∀ n : ℕ, (n:ℝ) ≤ s →
      δ ≤ exp (-2*(s*2^n))/2 →
      (n:ℝ)*E ≤ 1+144*(2*K)*(2*(1+C)+1+E)) :
    E ≤ bound K C / log (log (1/δ)) := by
  obtain ⟨s,n,hs₀,hc,hn,he,hl⟩ := parameters hδ hs
  rw [le_div_iff₀ (loglog_pos hδ hs)]
  have hu := h s hs₀ hc n hn he
  have hb := bound_pos hK hC
  unfold bound at *
  linarith [mul_le_mul_of_nonneg_left hl hE]

#print axioms threshold_pos
#print axioms bound_pos
#print axioms loglog_pos
#print axioms parameters
#print axioms rate

end ChebModulus
