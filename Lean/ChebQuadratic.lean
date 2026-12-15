import ChebTilt

/-! A holomorphic quadratic majorant adapted to the Joukowski map J.
Its real part agrees with the prescribed parabola on the unit circle.
Inside the disk the correction depends only on the modulus. -/
noncomputable section
open Real ChebBernstein
open scoped Classical ComplexConjugate

namespace ChebQuadratic

variable {f : ℝ → ℝ} {A d x t : ℝ} {u : ℂ}

def coord (u : ℂ) := (1 + u.re)/2

def Q (f : ℝ → ℝ) (x d A : ℝ) (u : ℂ) : ℂ :=
  let Y := ((1/2:ℝ):ℂ) * (1+u)
  (f x:ℂ) + (d:ℂ)*(Y-x) + (A:ℂ)*((Y-x)^2 + ((1/8:ℝ):ℂ)*(1-u^2))

lemma entire (f : ℝ → ℝ) (x d A : ℝ) : Differentiable ℂ (Q f x d A) := by
  unfold Q
  fun_prop

lemma real_part (f : ℝ → ℝ) (x d A : ℝ) (u : ℂ) :
    (Q f x d A u).re = f x + d * (coord u - x) +
      A * ((coord u - x)^2 + (1 - ‖u‖^2)/8) := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [Q,coord,pow_two,Complex.add_re,Complex.sub_re,Complex.mul_re,
    Complex.add_im,Complex.sub_im,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
    Complex.one_re,Complex.one_im]
  ring

lemma J_eq (hu : u ≠ 0) :
    J u = ((1/4:ℝ):ℂ) * (2 + (u + u⁻¹)) := by
  unfold J
  push_cast
  field_simp
  ring

lemma boundary_coord (hu : ‖u‖ = 1) {y : ℝ} (hy : J u = (y:ℂ)) :
    coord u = y := by
  have hn : u ≠ 0 := norm_ne_zero_iff.mp (by rw [hu]; norm_num)
  have hj : J u = (coord u:ℂ) := by
    rw [J_eq hn,Complex.inv_eq_conj hu, Complex.add_conj]
    unfold coord
    push_cast
    ring
  exact Complex.ofReal_injective (hj.symm.trans hy)

lemma inv_minus_conj (hu : u ≠ 0) (hu1 : ‖u‖ ≤ 1) :
    ‖u⁻¹ - conj u‖ = ‖u‖⁻¹ - ‖u‖ := by
  have hp := norm_pos_iff.mpr hu
  have hn : 0 ≤ 1 - ‖u‖^2 := by nlinarith
  apply mul_right_cancel₀ hp.ne'
  rw [← norm_mul,sub_mul,inv_mul_cancel₀ hu,mul_comm (conj u),Complex.mul_conj',
    ← Complex.ofReal_one,← Complex.ofReal_pow,← Complex.ofReal_sub,Complex.norm_real,Real.norm_of_nonneg hn,
    sub_mul,inv_mul_cancel₀ hp.ne',sq]

lemma coord_error (hu : u ≠ 0) (hu1 : ‖u‖ ≤ 1) (ht : 0 ≤ t) (ht1 : t ≤ 1)
    (hz : ‖J u - (x:ℂ)‖ ≤ t^2) (hr : ‖u‖⁻¹ - ‖u‖ ≤ 8*t) :
    |coord u - x| ≤ 3*t := by
  have hv := (Complex.abs_re_le_norm (u⁻¹ - conj u)).trans
    ((inv_minus_conj hu hu1).le.trans hr)
  rw [Complex.sub_re, Complex.conj_re] at hv
  have hj := (Complex.abs_re_le_norm (J u - (x:ℂ))).trans hz
  rw [Complex.sub_re,Complex.ofReal_re,J_eq hu] at hj
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,Complex.add_re,
    Complex.re_ofNat,zero_mul,sub_zero] at hj
  obtain ⟨h₁,h₂⟩ := abs_le.mp hv
  obtain ⟨h₃,h₄⟩ := abs_le.mp hj
  unfold coord
  exact abs_le.mpr ⟨by nlinarith,by nlinarith⟩

lemma upper (f : ℝ → ℝ) (hA : 0 ≤ A) (hd : |d| ≤ A)
    (hu1 : ‖u‖ ≤ 1) (ht : 0 ≤ t) (ht1 : t ≤ 1)
    (hc : |coord u - x| ≤ 3*t) (hr : 1 - ‖u‖ ≤ 2*t) :
    (Q f x d A u).re ≤ f x + 100*A*t := by
  have hd' : d * (coord u - x) ≤ A * (3*t) := by
    apply (le_abs_self _).trans
    rw [abs_mul]
    exact mul_le_mul hd hc (abs_nonneg _) hA
  have h₂ : (coord u - x)^2 ≤ 9*t := by
    have hs := pow_le_pow_left₀ (abs_nonneg _) hc 2
    rw [sq_abs] at hs
    nlinarith
  have h₃ : 1 - ‖u‖^2 ≤ 4*t := by
    have hh := mul_le_mul_of_nonneg_left (show 1 + ‖u‖ ≤ 2 by linarith)
      (show 0 ≤ 1 - ‖u‖ by linarith)
    nlinarith
  have hb : (coord u - x)^2 + (1 - ‖u‖^2)/8 ≤ 97*t := by linarith
  rw [real_part]
  linarith [mul_le_mul_of_nonneg_left hb hA]

#print axioms real_part
#print axioms coord_error
#print axioms upper

/-- For each supporting parabola, an entire polynomial extends the
boundary majorant with O(A*t) error throughout the t²-neighbourhood.
Both endpoints and the zero scale are included. -/
theorem majorant (hA : 0 ≤ A) (hx : x ∈ Set.Icc (0:ℝ) 1) (hd : |d| ≤ A)
    (hf : ∀ y ∈ Set.Icc (0:ℝ) 1, f y ≤ f x + d*(y-x) + A*(y-x)^2) :
    ∃ Q : ℂ → ℂ, Differentiable ℂ Q ∧
      (∀ v : ℂ, ‖v‖ = 1 → ∀ y ∈ Set.Icc (0:ℝ) 1,
        J v = (y:ℂ) → f y ≤ (Q v).re) ∧
      ∀ u : ℂ, u ≠ 0 → ‖u‖ ≤ 1 → ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
        ‖J u - (x:ℂ)‖ ≤ t^2 → (Q u).re ≤ f x + 100*A*t := by
  refine ⟨Q f x d A,entire _ _ _ _,?_,?_⟩
  · intro v hv y hy he
    rw [real_part,boundary_coord hv he,hv,one_pow,sub_self,zero_div,add_zero]
    exact hf y hy
  intro v hv hv1 s hs hs1 hz
  obtain ⟨h₁,h₂⟩ := ChebTilt.radial hv hv1 hs hs1 hx hz
  exact upper f hA hd hv1 hs hs1 (coord_error hv hv1 hs hs1 hz h₂) h₁

#print axioms majorant
end ChebQuadratic
