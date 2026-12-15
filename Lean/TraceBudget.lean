import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
Quantitative endgame for the trace problem. All assumptions in this file
are explicit finite inequalities. In particular this file does not assert
the analytic construction of the input arrays from an arithmetic measure.
-/
noncomputable section
namespace LogBudget
open Finset

/-- A Cauchy--Schwarz estimate for disjoint pieces of a cover. -/
theorem cover_cost {κ : Type*} (s : ℝ) (hs : 0 < s)
    (L : Finset κ) (p : κ → ℝ) {C : ℝ}
    (hm : 1 ≤ 2 * ∑ j ∈ L, p j)
    (he : s * (∑ j ∈ L, (p j)^2) ≤ C) :
    s ≤ 4 * C * L.card := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq L (fun _ => (1 : ℝ)) p
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one] at h
  have h2 : 1 ≤ 4 * ((∑ j ∈ L, p j) ^ 2) := by nlinarith
  have h3 := mul_le_mul_of_nonneg_left h hs.le
  have h4 := mul_le_mul_of_nonneg_left h2 hs.le
  have h5 := mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α := ℝ) L.card)
  linarith

/-- sm, cross and self are the total mass, mutual energy and self-energy
of the circle regularization. lead is the weighted logarithmic leading term. -/
theorem energy_cost {sm I cross self lead A B : ℝ} (hn : 0 ≤ sm)
    (hb : 0 ≤ 2 * A + B)
    (hneg : I * sm^2 - 2 * sm * cross + self ≤ 0)
    (hres : -B * sm ≤ self + 2 * sm * lead)
    (hcross : cross + lead ≤ A) :
    I * sm ≤ 2 * A + B := by
  rcases hn.eq_or_lt with e|e
  · simpa [← e] using hb
  apply le_of_mul_le_mul_left _ e
  linarith [mul_le_mul_of_nonneg_left hcross hn]

def charge (t d s : ℝ) : ℝ := if t ≤ s then d/s else 0

/-- A slot first becomes visible when its threshold is reached. From that
scale on the charges decrease geometrically, without a dependence on n. -/
theorem slot (t d : ℝ) (ht : 0 < t) (hd : 0 ≤ d) (n : ℕ) (s : ℝ) (hs : 0 < s) :
    ∑ j ∈ range n, charge t d (s * 2^j) ≤ 2*d / max t s := by
  induction n generalizing s with
  | zero => simp only [range_zero, sum_empty]; positivity
  | succ n ih =>
    rw [sum_range_succ']
    simp only [pow_zero,mul_one,pow_succ',← mul_assoc]
    have h := ih (s*2) (by positivity)
    by_cases hts : t ≤ s
    · rw [charge, if_pos hts,max_eq_right hts]
      rw [max_eq_right (show t ≤ s*2 by linarith)] at h
      refine (add_le_add_left h _).trans ?_
      apply le_of_eq
      field_simp
      ring
    · rw [charge,if_neg hts,add_zero]
      exact h.trans (div_le_div_of_nonneg_left (by positivity)
        (lt_of_lt_of_le ht (le_max_left _ _)) (max_le_max le_rfl (by linarith)))

variable {ι : Type*}
def weight (P : Finset ι) (t d : ι → ℝ) := ∑ i ∈ P, d i / t i
def size (P : Finset ι) (t d : ι → ℝ) (s : ℝ) :=
  ∑ i ∈ P, if t i ≤ s then d i else 0

theorem total_charge (P : Finset ι) (t d : ι → ℝ)
    (ht : ∀ i ∈ P, 0 < t i) (hd : ∀ i ∈ P, 0 ≤ d i)
    (n : ℕ) (s : ℝ) (hs : 0 < s) :
    ∑ j ∈ range n, size P t d (s * 2^j) / (s * 2^j) ≤ 2 * weight P t d := by
  simp only [size, weight, div_eq_mul_inv, Finset.sum_mul, Finset.mul_sum]
  simp only [← div_eq_mul_inv]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun i hi => ?_
  simp only [ite_div, zero_div]
  refine (slot _ _ (ht i hi) (hd i hi) n s hs).trans ?_
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_left (mul_nonneg (by norm_num) (hd i hi))
    (ht i hi) (le_max_left _ _)


/-- The rational derivative either has a non-negligible logarithmic
exceptional set, or its monotonicity intervals cover at least half the mass.
In the second branch p is the array of retained masses. -/
def Visible (s D C : ℝ) : Prop :=
  s ≤ C * (D + 1) ∨
  ∃ (n : ℕ) (p : ℕ → ℝ), (n : ℝ) ≤ 3 * D + 1 ∧
    1 ≤ 2 * ∑ j ∈ range n, p j ∧ s * (∑ j ∈ range n, (p j)^2) ≤ C

lemma visible_bound {s D C : ℝ} (hs : 0 < s) (hC : 0 ≤ C) (h : Visible s D C) :
    s ≤ 12 * C * (D + 1) := by
  rcases h with h|⟨n,p,hn,hm,he⟩
  · linarith
  · have h' := cover_cost s hs (range n) p hm he
    rw [card_range] at h'
    linarith [mul_le_mul_of_nonneg_left hn hC]

/-- Dyadic charge estimate with the extra additive 1 from pole counting. -/
theorem dyadic (P : Finset ι) (t d : ι → ℝ)
    (ht : ∀ i ∈ P, 0 < t i) (hd : ∀ i ∈ P, 0 ≤ d i)
    (n : ℕ) (s C : ℝ) (hs : 1 ≤ s) (hC : 0 ≤ C)
    (hv : ∀ j ∈ range n, Visible (s*2^j) (size P t d (s*2^j)) C) :
    (n : ℝ) ≤ 24 * C * (weight P t d + 1) := by
  have hs' : 0 < s := by linarith
  have h := total_charge P t d ht hd n s hs'
  have h1 : ∑ j ∈ range n, 1 / (s * 2^j) ≤ 2 := by
    have h0 := slot 1 1 one_pos zero_le_one n s hs'
    have hs1 (j : ℕ) : 1 ≤ s * 2^j :=
      hs.trans (le_mul_of_one_le_right hs'.le (one_le_pow₀ (by norm_num)))
    simp only [charge,if_pos (hs1 _),max_eq_right hs,mul_one] at h0
    exact h0.trans (div_le_self (by norm_num) hs)
  have hc (j : ℕ) (hj : j ∈ range n) :
      1 ≤ 12 * C * (size P t d (s * 2^j) / (s * 2^j) + 1 / (s * 2^j)) := by
    have hp : 0 < s*2^j := by positivity
    rw [← add_div, ← mul_div_assoc, one_le_div hp]
    exact visible_bound hp hC (hv j hj)
  have hi := Finset.sum_le_sum hc
  rw [← Finset.mul_sum, Finset.sum_add_distrib, sum_const,card_range,nsmul_eq_mul,mul_one] at hi
  exact hi.trans (by nlinarith [mul_le_mul_of_nonneg_left (add_le_add h h1) hC])

/-- A finite system of energy and concentration estimates forces an
inverse bound in the number of tested scales. No limit argument is used. -/
theorem quantitative (P : Finset ι) (t d : ι → ℝ)
    (ht : ∀ i ∈ P, 0 < t i) (hd : ∀ i ∈ P, 0 ≤ d i)
    (n : ℕ) (s C : ℝ) (hs : 1 ≤ s) (hC : 0 ≤ C)
    (hv : ∀ j ∈ range n, Visible (s*2^j) (size P t d (s*2^j)) C)
    {I cross self lead A B : ℝ} (hI : 0 ≤ I) (hb : 0 ≤ 2 * A + B)
    (hneg : I * (weight P t d)^2 - 2 * weight P t d * cross + self ≤ 0)
    (hres : -B * weight P t d ≤ self + 2 * weight P t d * lead)
    (hcross : cross + lead ≤ A) :
    n * I ≤ 24 * C * (2*A + B + I) := by
  have hw : 0 ≤ weight P t d :=
    sum_nonneg (fun i hi => div_nonneg (hd i hi) (ht i hi).le)
  have he := energy_cost hw hb hneg hres hcross
  have hd' := mul_le_mul_of_nonneg_right (dyadic P t d ht hd n s C hs hC hv) hI
  linarith [mul_le_mul_of_nonneg_left he hC]

/-- Existential inputs for one finite scale test. An index stands for
one factor, t is its positive cost denominator and d its degree. -/
def Test (n : ℕ) (C A B I : ℝ) : Prop :=
  ∃ (P : Finset ℕ) (t d : ℕ → ℝ) (s cross self lead : ℝ),
    (∀ i ∈ P, 0 < t i) ∧ (∀ i ∈ P, 0 ≤ d i) ∧ 1 ≤ s ∧
    (∀ j ∈ range n, Visible (s*2^j) (size P t d (s*2^j)) C) ∧
    I * (weight P t d)^2 - 2 * weight P t d * cross + self ≤ 0 ∧
    -B * weight P t d ≤ self + 2 * weight P t d * lead ∧ cross + lead ≤ A

theorem vanishing {C A B I : ℝ} (hC : 0 ≤ C) (hb : 0 ≤ 2*A+B)
    (hI : 0 ≤ I) (htest : ∀ n, Test n C A B I) : I = 0 := by
  by_contra h
  have hp := lt_of_le_of_ne hI (Ne.symm h)
  obtain ⟨n,hn⟩ := exists_nat_gt ((24 * C * (2*A + B + I))/I)
  obtain ⟨P,t,d,s,cross,self,lead,ht,hd,hs,hv,hneg,hres,hcross⟩ := htest n
  exact (not_lt_of_ge (quantitative P t d ht hd n s C hs hC hv hI hb hneg hres hcross))
    ((div_lt_iff₀ hp).mp hn)

#print axioms cover_cost
#print axioms energy_cost
#print axioms slot
#print axioms quantitative
#print axioms vanishing
end LogBudget

