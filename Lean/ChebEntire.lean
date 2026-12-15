import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Supergeometric approximation of real parts of entire functions on real intervals. -/

noncomputable section
open Filter Real Polynomial
open scoped Classical Topology
namespace ChebEntire

/-- Real parts of the Taylor coefficients at the origin. -/
def coef (F : ℂ → ℂ) (n : ℕ) : ℝ :=
  (((n.factorial : ℂ)⁻¹) * iteratedDeriv n F 0).re

theorem series {F : ℂ → ℂ} (hf : Differentiable ℂ F) (x : ℝ) :
    HasSum (fun k : ℕ => coef F k * x^k) (F (x : ℂ)).re := by
  have h : HasSum (fun k : ℕ =>
      ((k.factorial : ℂ)⁻¹ * iteratedDeriv k F 0) * (x : ℂ)^k) (F (x : ℂ)) := by
    convert! Complex.hasSum_taylorSeries_of_entire hf 0 (x : ℂ) using 1
    funext k
    simp only [smul_eq_mul, sub_zero]
    ring
  simpa only [coef, ← Complex.ofReal_pow, Complex.re_mul_ofReal] using Complex.hasSum_re h

def trunc (a : ℕ → ℝ) (n : ℕ) : Polynomial ℝ :=
  ∑ k ∈ Finset.range (n + 1), monomial k (a k)

lemma trunc_degree (a : ℕ → ℝ) (n : ℕ) : (trunc a n).natDegree ≤ n :=
  natDegree_sum_le_of_forall_le _ _ fun _ hk =>
    (natDegree_monomial_le _).trans (Nat.le_of_lt_succ (Finset.mem_range.mp hk))

lemma trunc_eval (a : ℕ → ℝ) (n : ℕ) (x : ℝ) :
    (trunc a n).eval x = ∑ k ∈ Finset.range (n + 1), a k * x^k := by
  simp only [trunc, eval_finsetSum, eval_monomial]

private lemma term {R c x a : ℝ} (hR : 1 ≤ R) (hc : 0 < c) (hx : |x| ≤ R)
    (n j : ℕ) (ha : |a * (2 * R * exp c)^(j + (n + 1))| ≤ 1) :
    ‖a * x^(j + (n + 1))‖ ≤ exp (-c * n) / 2 * (1/2 : ℝ)^j := by
  have hR' : 0 < R := by linarith
  have hh : |x| ≤ 2 * R * exp c * (exp (-c) * (1/2)) := by
    have he : exp c * exp (-c) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
    calc
      _ ≤ R := hx
      _ = R * (exp c * exp (-c)) := by rw [he, mul_one]
      _ = _ := by ring
  have he' := pow_le_pow_of_le_one (exp_pos (-c)).le
    (exp_le_one_iff.mpr (neg_nonpos.mpr hc.le)) ((Nat.le_succ n).trans (Nat.le_add_left _ j))
  have hhalf := pow_le_pow_of_le_one (show (0 : ℝ) ≤ 1/2 by norm_num) (by norm_num)
    (show j + 1 ≤ j + (n + 1) by omega)
  rw [Real.norm_eq_abs, abs_mul, abs_pow]
  calc
    _ ≤ |a| * (2 * R * exp c * (exp (-c) * (1/2)))^(j + (n + 1)) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hh _) (abs_nonneg _)
    _ = |a * (2 * R * exp c)^(j + (n + 1))| *
        (exp (-c)^(j + (n + 1)) * (1/2 : ℝ)^(j + (n + 1))) := by
      rw [abs_mul, abs_of_pos (show 0 < (2 * R * exp c)^(j + (n + 1)) by positivity),
        mul_pow, mul_pow (exp (-c)), mul_assoc |a|]
    _ ≤ 1 * (exp (-c)^n * (1/2 : ℝ)^(j + 1)) :=
      mul_le_mul ha (mul_le_mul he' hhalf (by positivity) (by positivity))
        (by positivity) zero_le_one
    _ = _ := by rw [mul_comm (-c) (n : ℝ), exp_nat_mul, pow_succ]; ring

/-- The truncations of any everywhere convergent power series attain any fixed
exponential accuracy on a prescribed bounded interval once the degree is large enough. -/
theorem approx_series {f : ℝ → ℝ} {a : ℕ → ℝ}
    (hf : ∀ x : ℝ, HasSum (fun k : ℕ => a k * x^k) (f x))
    (R c : ℝ) (hR : 1 ≤ R) (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, ∀ x : ℝ, |x| ≤ R →
      |f x - (trunc a n).eval x| ≤ exp (-c * n) := by
  have hS : ∀ᶠ k : ℕ in atTop, |a k * (2 * R * exp c)^k| ≤ 1 :=
    ((hf (2 * R * exp c)).summable.tendsto_atTop_zero.abs.eventually_lt_const
      (show |(0 : ℝ)| < 1 by norm_num)).mono fun _ h => h.le
  obtain ⟨N, hN⟩ := eventually_atTop.mp hS
  filter_upwards [eventually_ge_atTop N] with n hn
  intro x hx
  have htail : HasSum (fun j : ℕ => a (j + (n + 1)) * x^(j + (n + 1)))
      (f x - (trunc a n).eval x) := by
    rw [hasSum_nat_add_iff (f := fun k : ℕ => a k * x^k) (n + 1), trunc_eval, sub_add_cancel]
    exact hf x
  have hgeom : HasSum (fun j : ℕ => exp (-c * n) / 2 * (1/2 : ℝ)^j) (exp (-c * n)) := by
    convert! (hasSum_geometric_of_lt_one (show (0 : ℝ) ≤ 1/2 by norm_num)
      (by norm_num)).mul_left (exp (-c * n) / 2) using 1
    ring
  rw [← Real.norm_eq_abs]
  exact htail.norm_le_of_bounded hgeom fun j =>
    term hR hc hx n j (hN _ (hn.trans ((Nat.le_succ n).trans (Nat.le_add_left _ j))))

/-- Uniform supergeometric approximation on a real interval. No reality
condition on the entire function is needed when approximating its real part. -/
theorem approx {F : ℂ → ℂ} (hf : Differentiable ℂ F)
    (R c : ℝ) (hR : 1 ≤ R) (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, ∃ P : Polynomial ℝ, P.natDegree ≤ n ∧
      ∀ x : ℝ, |x| ≤ R → |(F (x : ℂ)).re - P.eval x| ≤ exp (-c * n) := by
  filter_upwards [approx_series (f := fun x : ℝ => (F (x : ℂ)).re) (series hf) R c hR hc]
    with n h
  exact ⟨trunc (coef F) n, trunc_degree _ _, h⟩

#print axioms ChebEntire.approx_series
#print axioms ChebEntire.approx
end ChebEntire

