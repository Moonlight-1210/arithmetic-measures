import ChebNegative

/-! Shifted finite energy budgets. The logarithmic field has shift
H per unit of degree and truncation error e+C*y. No sign condition is
imposed on H, on the unshifted energy, or on the shifted energy. -/
noncomputable section
open Real Finset MeasureTheory TraceRoots TraceBridge
open scoped Classical

namespace ChebBudget

variable {A B : Finset P} {a : P → ℝ} {H C e s : ℝ} {μ : Measure ℝ}

/-- The cost of the self-interactions when the entire deleted list
is regularized at common radius exp(-2s). -/
lemma tail_cost (ha : ∀ p ∈ B, 0 ≤ a p) (hs₀ : 0 ≤ s)
    (hsmall : ∀ p ∈ B, a p ≤ exp (-s)) :
    (∑ p ∈ B, (a p)^2 * (p.natDegree:ℝ) * log (1/(exp (-s))^2)) ≤
      (2*s*exp (-s)) * mass B a := by
  unfold mass
  rw [Finset.mul_sum]
  apply sum_le_sum
  intro p hp
  rw [one_div,log_inv,log_pow,log_exp]
  have hh := mul_le_mul_of_nonneg_right (hsmall p hp)
    (show 0 ≤ 2*s*a p*(p.natDegree:ℝ) by have := ha p hp; positivity)
  norm_num
  linarith

lemma weighted_mixed
    (ha : ∀ p ∈ A, 0 < a p) (hd : ∀ p ∈ A, 0 < p.natDegree)
    (hm : mass A a = 1) (hc : 0 ≤ C)
    (hu : ∀ B ⊆ A, ∀ y : ℝ, 0 < y → y ≤ 1 →
      mixed μ B a (fun _ => y) + H * mass B a ≤ e + C*y)
    (hb : B ⊆ A) (hsmall : ∀ p ∈ B, e ≤ (a p)^2) :
    mixed μ B (W a) (Y a) + H * mass B (W a) ≤ 1+C := by
  have hone (p : P) (hp : p ∈ B) :
      W a p * average μ p (Y a p) + H * (W a p * p.natDegree) ≤
        (1+C) * (a p * p.natDegree) := by
    have hpos := ha p (hb hp)
    have hdeg : (1:ℝ) ≤ p.natDegree := by exact_mod_cast hd p (hb hp)
    have hy : Y a p ≤ 1 :=
      Real.exp_le_one_iff.mpr (by linarith [t_nonneg a p])
    have hcut := hu _ (singleton_subset_iff.mpr (hb hp)) (Y a p) (exp_pos _) hy
    rw [mixed,mass,sum_singleton,sum_singleton] at hcut
    have hcost := mul_le_mul_of_nonneg_left (Y_bound hpos) hc
    have h₁ : average μ p (Y a p) + H * p.natDegree ≤ (1+C)*a p := by
      apply le_of_mul_le_mul_left _ hpos
      linarith [hsmall p hp]
    have hw := W_bounds a p
    calc
      _ = W a p * (average μ p (Y a p) + H * p.natDegree) := by ring
      _ ≤ W a p * ((1+C)*a p) := mul_le_mul_of_nonneg_left h₁ hw.1.le
      _ ≤ (1+C)*a p := mul_le_of_le_one_left (by positivity) hw.2
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_mul_of_one_le_right hpos.le hdeg) (by positivity)
  have hm' : mass B a ≤ 1 := (sum_le_sum_of_subset_of_nonneg hb fun p hp _ =>
    mul_nonneg (ha p hp).le (Nat.cast_nonneg (α:=ℝ) p.natDegree)).trans hm.le
  have hsum := sum_le_sum hone
  rw [sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum] at hsum
  exact hsum.trans (mul_le_of_le_one_right (by positivity) hm')

lemma retained_cost (B : Finset P) (a : P → ℝ) :
    (∑ p ∈ B, (W a p)^2 * (p.natDegree:ℝ) * log (1/(Y a p)^2)) ≤
      1 * mass B (W a) := by
  rw [one_mul]
  exact le_of_eq (sum_congr rfl fun p _ => W_cancel a p)

#print axioms weighted_mixed

variable [IsProbabilityMeasure μ] [NullSingletonClass μ]

/-- The discarded mass times shifted energy. Degree positivity and
unit mass are unnecessary here, but are included for a common interface
with the retained-list bound. -/
theorem tail_energy (hi : TraceGood.finiteLog μ) (hfirst : Integrable (fun x : ℝ => x) μ)
    (hn : ∀ p ∈ A, p ≠ 0) (hs : ∀ p ∈ A, (p.aroots ℂ).Nodup)
    (hsep : Separated A) (ha : ∀ p ∈ A, 0 < a p)
    (_hd : ∀ p ∈ A, 0 < p.natDegree) (_hm : mass A a = 1)
    (he : 0 ≤ e) (hc : 0 ≤ C)
    (hu : ∀ B ⊆ A, ∀ y : ℝ, 0 < y → y ≤ 1 →
      mixed μ B a (fun _ => y) + H * mass B a ≤ e + C*y)
    (hb : B ⊆ A) (hs₀ : 0 ≤ s) (hsmall : ∀ p ∈ B, a p ≤ exp (-s)) :
    mass B a * (TraceEmbedding.energy μ + 2*H) ≤ 2*(C+s)*exp (-s) + 2*e := by
  have hw (p) (hp : p ∈ B) : 0 ≤ a p := (ha p (hb hp)).le
  have hy (p : P) (_ : p ∈ B) : 0 < exp (-s) := exp_pos _
  have hneg := ChebNegative.negative hi hfirst hs B hb a (fun _ => exp (-s)) hw hy
  have hdual := hu B hb (exp (-s)) (exp_pos _) (exp_le_one_iff.mpr (neg_nonpos.mpr hs₀))
  have hv := tail_cost hw hs₀ hsmall
  have hpos : 0 ≤ 2*(e+C*exp (-s)) + 2*s*exp (-s) := by positivity
  have h := ChebNegative.circle_cost hn hs hsep hb hw hy hneg hdual hv hpos
  exact h.trans_eq (by ring)

/-- The weighted degree of the retained family times shifted energy.
Each coefficient is tested at its own truncation scale. -/
theorem retained_energy (hi : TraceGood.finiteLog μ) (hfirst : Integrable (fun x : ℝ => x) μ)
    (hn : ∀ p ∈ A, p ≠ 0) (hs : ∀ p ∈ A, (p.aroots ℂ).Nodup)
    (hsep : Separated A) (ha : ∀ p ∈ A, 0 < a p)
    (hd : ∀ p ∈ A, 0 < p.natDegree) (hm : mass A a = 1)
    (_he : 0 ≤ e) (hc : 0 ≤ C)
    (hu : ∀ B ⊆ A, ∀ y : ℝ, 0 < y → y ≤ 1 →
      mixed μ B a (fun _ => y) + H * mass B a ≤ e + C*y)
    (hb : B ⊆ A) (hsmall : ∀ p ∈ B, e ≤ (a p)^2) :
    (∑ p ∈ B, (p.natDegree:ℝ)/(4*t a p+2)) * (TraceEmbedding.energy μ + 2*H) ≤
      2*(1+C)+1 := by
  have hw (p) (_ : p ∈ B) : 0 ≤ W a p := (W_bounds a p).1.le
  have hy (p) (_ : p ∈ B) : 0 < Y a p := exp_pos _
  have hneg := ChebNegative.negative hi hfirst hs B hb (W a) (Y a) hw hy
  have hdual := weighted_mixed ha hd hm hc hu hb hsmall
  have h := ChebNegative.circle_cost hn hs hsep hb hw hy hneg hdual
    (retained_cost B a) (by positivity)
  have hid : (∑ p ∈ B, (p.natDegree:ℝ)/(4*t a p+2)) = mass B (W a) := by
    exact sum_congr rfl fun p _ => by unfold W; ring
  rw [hid]
  exact h

#print axioms tail_energy
#print axioms retained_energy

end ChebBudget
