import SweepBase
import SweepInterval

/-!
Disk bounds for a negative real point and a conjugate pair close to the
interior of the slit. The quadratic error in the sum of focal distances
gives a linear bound for the radial defect.
-/
noncomputable section
open SweepBase ChebBernstein
open scoped ComplexConjugate
namespace CubicDisk

theorem real {s : ℝ} (hs : -7/2 < s) (ht : s < -17/5) :
    1/17 ≤ ‖u (s:ℂ)‖ ∧ ‖u (s:ℂ)‖ ≤ 2/15 := by
  have he := ellipse (u_ne (s:ℂ))
  rw [J_u,Complex.norm_real,Real.norm_eq_abs,abs_of_nonpos (by linarith : s ≤ 0),
    ← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonpos (by linarith : s - 1 ≤ 0)] at he
  have hp := norm_pos_iff.mpr (u_ne (s:ℂ))
  have h₁ : ‖u (s:ℂ)‖⁻¹ ≤ 17 := by linarith
  have h₂ : 15/2 ≤ ‖u (s:ℂ)‖⁻¹ := by linarith [u_le (s:ℂ)]
  constructor
  · linarith [mul_le_mul_of_nonneg_right h₁ hp.le,inv_mul_cancel₀ hp.ne']
  · linarith [mul_le_mul_of_nonneg_right h₂ hp.le,inv_mul_cancel₀ hp.ne']

variable {z : ℂ}

theorem lt (hc : 0 < z.im) : ‖u z‖ < 1 := by
  refine (u_le z).lt_of_ne ?_
  intro he
  obtain ⟨x,_,hx⟩ := boundary he
  rw [J_u] at hx
  rw [hx,Complex.ofReal_im] at hc
  exact lt_irrefl _ hc

lemma unique {a : ℂ} (ha : a ≠ 0) (hb : ‖a‖ < 1) (hj : J a = z) : u z = a := by
  have hd : ‖u z * a‖ < 1 := by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (u_le z)).trans_lt hb
  have hn : u z * a - 1 ≠ 0 := sub_ne_zero.mpr fun e => by
    rw [e,norm_one] at hd
    exact lt_irrefl _ hd
  have he := SweepInterval.J_diff (u_ne z) ha
  have he' : 4 * u z * a ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) (u_ne z)) ha
  rw [J_u,hj,sub_self,eq_div_iff he',zero_mul] at he
  exact sub_eq_zero.mp ((mul_eq_zero.mp he.symm).resolve_right hn)

theorem conjugate (hc : 0 < z.im) : u (conj z) = conj (u z) := by
  have hn : conj (u z) ≠ 0 := by
    rw [← norm_ne_zero_iff,Complex.norm_conj]
    exact norm_ne_zero_iff.mpr (u_ne z)
  apply unique hn (by rw [Complex.norm_conj]; exact lt hc)
  have h := congrArg (conj : ℂ → ℂ) (J_u z)
  simpa [J,map_ofNat] using h

private lemma focal {a b x : ℝ} (ha : 2/5 ≤ a) (hx : x^2 = a^2 + b^2) :
    x ≤ a + (5/4)*b^2 := by
  have hh : x^2 ≤ (a + (5/4)*b^2)^2 := by
    nlinarith only [hx,mul_le_mul_of_nonneg_right ha (sq_nonneg b),sq_nonneg (b^2)]
  nlinarith [sq_nonneg b]

lemma radial (ha : 1/2 < z.re) (hb : z.re < 3/5) (hc : 0 < z.im) :
    1 - ‖u z‖ ≤ 5/2*z.im := by
  have h₁ : ‖z‖ ≤ z.re + 5/4*z.im^2 := by
    apply focal (by linarith)
    rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
    ring
  have h₂ : ‖z-1‖ ≤ 1 - z.re + 5/4*z.im^2 := by
    apply focal (by linarith)
    rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply,Complex.sub_re,Complex.one_re,
      Complex.sub_im,Complex.one_im]
    ring
  have he := ellipse (u_ne z)
  rw [J_u] at he
  have h₃ : ‖u z‖ + ‖u z‖⁻¹ ≤ 2 + 5*z.im^2 := by linarith
  have hp := norm_pos_iff.mpr (u_ne z)
  have h₄ : (1 - ‖u z‖)^2 ≤ 5*z.im^2 := by
    nlinarith only [mul_le_mul_of_nonneg_right h₃ hp.le,inv_mul_cancel₀ hp.ne',
      mul_le_of_le_one_right (sq_nonneg z.im) (u_le z)]
  nlinarith [sq_nonneg z.im]

theorem bounds (ha : 1/2 < z.re) (hb : z.re < 3/5) (hc : 0 < z.im)
    (hd : z.im < 1/40000) : 99/100 ≤ ‖u z‖ ∧ 1 - ‖u z‖^2 ≤ 1/8000 := by
  have h := radial ha hb hc
  constructor
  · linarith
  · linarith [sq_nonneg (1 - ‖u z‖)]

#print axioms real
#print axioms lt
#print axioms unique
#print axioms conjugate
#print axioms radial
#print axioms bounds
end CubicDisk
