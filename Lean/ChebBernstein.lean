import TraceFull
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
The Bernstein–Walsh estimate on the unit interval. Pulling p back by
J(u) = (1+u)²/(4u) and multiplying by u^deg(p) gives an entire function.
The focal distances provide the exact ellipse parameter, giving the
uniform exponent 2t for the t²-neighbourhood of the interval.
-/
noncomputable section
open Real Polynomial TraceRoots Metric
open scoped Classical ComplexConjugate
namespace ChebBernstein

def J (u : ℂ) : ℂ := ((u + 1)^2 / 4) / u

/-- Every point has a preimage in the punctured closed unit disk. -/
theorem preimage (z : ℂ) : ∃ u : ℂ, u ≠ 0 ∧ ‖u‖ ≤ 1 ∧ J u = z := by
  obtain ⟨v, hv⟩ := IsAlgClosed.exists_pow_nat_eq ((2*z - 1)^2 - 1) (show 0 < 2 by decide)
  have hp : (2*z - 1 + v) * (2*z - 1 - v) = 1 := by linear_combination -hv
  have hne := mul_ne_zero_iff.mp (show (2*z - 1 + v) * (2*z - 1 - v) ≠ 0 by rw [hp]; norm_num)
  by_cases h : ‖2*z - 1 + v‖ ≤ 1
  · refine ⟨_, hne.1, h, ?_⟩
    rw [J, div_eq_iff hne.1, div_eq_iff (by norm_num : (4:ℂ) ≠ 0)]
    linear_combination hv
  have hl : ‖2*z - 1 - v‖ ≤ 1 := by
    have he := congrArg norm hp
    rw [norm_mul, norm_one] at he
    by_contra! hh
    nlinarith [lt_of_not_ge h]
  refine ⟨_, hne.2, hl, ?_⟩
  rw [J, div_eq_iff hne.2, div_eq_iff (by norm_num : (4:ℂ) ≠ 0)]
  linear_combination hv

lemma boundary {u : ℂ} (hu : ‖u‖ = 1) :
    ∃ x ∈ Set.Icc (0:ℝ) 1, J u = (x:ℂ) := by
  have hu0 : u ≠ 0 := norm_ne_zero_iff.mp (by rw [hu]; norm_num)
  obtain ⟨hl, hr⟩ := abs_le.mp ((Complex.abs_re_le_norm u).trans hu.le)
  refine ⟨(1 + u.re) / 2, ⟨by linarith, by linarith⟩, ?_⟩
  calc
    J u = (2 + (u + u⁻¹)) / 4 := by unfold J; field_simp; ring
    _ = _ := by rw [Complex.inv_eq_conj hu, Complex.add_conj]; push_cast; ring

/-- The polynomial extension at zero written using the coefficient expansion. -/
def pullback (p : TraceRoots.P) (u : ℂ) : ℂ :=
  ∑ i ∈ Finset.range (p.natDegree + 1),
    (p.coeff i : ℂ) * ((u + 1)^2 / 4)^i * u^(p.natDegree - i)

lemma entire (p : TraceRoots.P) : Differentiable ℂ (pullback p) := by
  unfold pullback
  apply Differentiable.fun_sum
  intro i _
  fun_prop

lemma pullback_eq (p : TraceRoots.P) {u : ℂ} (hu : u ≠ 0) :
    pullback p u = u^p.natDegree * aeval (J u) p := by
  rw [pullback, aeval_eq_sum_range, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have hd : i ≤ p.natDegree := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  have he : u^p.natDegree = u^(p.natDegree - i) * u^i := by
    rw [← pow_add, Nat.sub_add_cancel hd]
  rw [zsmul_eq_mul, J, div_pow ((u + 1)^2 / 4) u, he]
  field_simp

/-- Maximum modulus on the pullback disk. -/
theorem disk (p : TraceRoots.P) {M : ℝ}
    (h : ∀ x ∈ Set.Icc (0:ℝ) 1, ‖aeval (x:ℂ) p‖ ≤ M)
    {u : ℂ} (hu : ‖u‖ ≤ 1) : ‖pullback p u‖ ≤ M := by
  refine Complex.norm_le_of_forall_mem_frontier_norm_le
    (U := closedBall (0:ℂ) 1) isBounded_closedBall (entire p).diffContOnCl ?_ ?_
  · intro v hv
    rw [frontier_closedBall _ one_ne_zero, mem_sphere, dist_zero_right] at hv
    obtain ⟨x, hx, he⟩ := boundary hv
    have hv0 : v ≠ 0 := norm_ne_zero_iff.mp (by rw [hv]; norm_num)
    rw [pullback_eq p hv0, he, norm_mul, norm_pow, hv, one_pow, one_mul]
    exact h x hx
  rw [isClosed_closedBall.closure_eq, mem_closedBall, dist_zero_right]
  exact hu

/-- The sum of focal distances determines the ellipse parameter. -/
theorem ellipse {u : ℂ} (hu : u ≠ 0) :
    ‖J u‖ + ‖J u - 1‖ = (‖u‖ + ‖u‖⁻¹)/2 := by
  have he : J u - 1 = ((u - 1)^2 / 4) / u := by unfold J; field_simp; ring
  have h := parallelogram_law_with_norm ℂ u 1
  rw [norm_one] at h
  rw [he, J, norm_div, norm_div, norm_pow, norm_div, norm_div, norm_pow,
    Complex.norm_ofNat]
  have hu' := norm_ne_zero_iff.mpr hu
  field_simp
  linarith

lemma focal_bound {t x : ℝ} {z : ℂ} (hx : x ∈ Set.Icc (0:ℝ) 1)
    (hz : ‖z - (x:ℂ)‖ ≤ t^2) : ‖z‖ + ‖z - 1‖ ≤ 1 + 2*t^2 := by
  have h₁ := norm_add_le (z - (x:ℂ)) (x:ℂ)
  have h₂ := norm_add_le (z - (x:ℂ)) ((x:ℂ) - 1)
  rw [sub_add_cancel, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hx.1] at h₁
  rw [sub_add_sub_cancel, ← Complex.ofReal_one, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr hx.2)] at h₂
  rw [Complex.ofReal_one] at h₂
  linarith

lemma log_bound {v t : ℝ} (hv : 0 < v) (hv1 : v ≤ 1) (ht : 0 ≤ t)
    (h : (v + v⁻¹)/2 ≤ 1 + 2*t^2) : log (v⁻¹) ≤ 2*t := by
  have hl : 0 ≤ log (v⁻¹) / 2 :=
    div_nonneg (log_nonneg ((one_le_inv₀ hv).mpr hv1)) (by norm_num)
  have he := cosh_two_mul (log (v⁻¹) / 2)
  rw [show 2 * (log (v⁻¹) / 2) = log (v⁻¹) by ring, cosh_eq, exp_neg,
    exp_log (inv_pos.mpr hv), inv_inv, cosh_sq] at he
  have hs := pow_le_pow_left₀ hl (self_le_sinh_iff.mpr hl) 2
  nlinarith

/-- Bernstein–Walsh inequality for the t²-neighbourhood of [0,1].
The exponent 2t is valid at all scales, including t = 0. -/
theorem bernstein (p : TraceRoots.P) {b t x : ℝ} {z : ℂ}
    (h : ∀ x ∈ Set.Icc (0:ℝ) 1, ‖aeval (x:ℂ) p‖ ≤ exp (-b*p.natDegree))
    (ht : 0 ≤ t) (hx : x ∈ Set.Icc (0:ℝ) 1) (hz : ‖z - (x:ℂ)‖ ≤ t^2) :
    ‖aeval z p‖ ≤ exp ((-b + 2*t)*p.natDegree) := by
  obtain ⟨u, hu, hu1, rfl⟩ := preimage z
  have hu0 := norm_pos_iff.mpr hu
  have hl := log_bound hu0 hu1 ht ((ellipse hu).ge.trans (focal_bound hx hz))
  have hp := disk p h hu1
  rw [pullback_eq p hu, norm_mul, norm_pow] at hp
  calc
    _ ≤ (‖u‖⁻¹)^p.natDegree * exp (-b*p.natDegree) := by
      rw [inv_pow, ← div_eq_inv_mul, le_div_iff₀ (pow_pos hu0 _), mul_comm]
      exact hp
    _ = exp (p.natDegree * log (‖u‖⁻¹) + -b*p.natDegree) := by
      rw [exp_add, exp_nat_mul, exp_log (inv_pos.mpr hu0)]
    _ ≤ _ := exp_le_exp.mpr (by
      linarith [mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α:=ℝ) p.natDegree)])

#print axioms ChebBernstein.disk
#print axioms ChebBernstein.bernstein
end ChebBernstein

