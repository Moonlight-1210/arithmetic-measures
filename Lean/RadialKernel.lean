import RadialBase

/-!
Uniform lower comparison for the radially smoothed kernel. Off the
diagonal each disk factor loses at most half of the radial logarithm.
The diagonal receives a separate logarithmic correction.
-/
noncomputable section
open Real SweepBase RadialBase
open scoped ComplexConjugate
namespace RadialKernel

variable {r : ℝ} {x : ℂ}

lemma distance (hr : 0 < r) (hx : ‖x‖ ≤ 1) :
    1-r ≤ ‖1-(r:ℂ)*x‖ := by
  have h := norm_sub_norm_le (1:ℂ) ((r:ℂ)*x)
  rw [norm_one,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr] at h
  exact le_trans (sub_le_sub_left (mul_le_of_le_one_right hr.le hx) 1) h

lemma square (hr : 0 < r) (hr1 : r < 1) (hx : ‖x‖ ≤ 1) :
    r * ‖1-x‖^2 ≤ ‖1-(r:ℂ)*x‖^2 := by
  have hh := mul_nonneg (sub_nonneg.mpr hr1.le)
    (sub_nonneg.mpr (mul_le_one₀ hr1.le (sq_nonneg ‖x‖)
      (pow_le_one₀ (norm_nonneg x) hx (n:=2))))
  rw [← Complex.normSq_eq_norm_sq,← Complex.normSq_eq_norm_sq,Complex.normSq_sub,
    Complex.normSq_sub,Complex.normSq_mul,Complex.normSq_one,Complex.normSq_eq_norm_sq,
    Complex.normSq_eq_norm_sq,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr,
    one_mul,one_mul,Complex.conj_re,Complex.conj_re,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im]
  linarith

lemma radial (hr : 0 < r) (hr1 : r < 1) (hx : ‖x‖ ≤ 1) (hn : 1-x ≠ 0) :
    log ‖1-x‖ + log r/2 ≤ log ‖1-(r:ℂ)*x‖ := by
  have ha := norm_pos_iff.mpr hn
  have hh := log_le_log (mul_pos hr (pow_pos ha 2)) (square hr hr1 hx)
  rw [log_mul hr.ne' (pow_pos ha 2).ne',log_pow,log_pow] at hh
  push_cast at hh
  linarith

lemma product (z w : ℂ) :
    ‖conj (u z) * u w‖ ≤ 1 ∧ ‖u z * u w‖ ≤ 1 := by
  rw [norm_mul,Complex.norm_conj,norm_mul]
  exact ⟨mul_le_one₀ (u_le z) (norm_nonneg _) (u_le w),
    mul_le_one₀ (u_le z) (norm_nonneg _) (u_le w)⟩

theorem bound (hr : 0 < r) (hr1 : r < 1) (z w : ℂ) :
    log ‖z-w‖ - G z - G w + defect z*defect w/8 + log r -
      (if z=w then log 4 - 2*log (1-r) else 0) ≤ B r z w := by
  obtain ⟨h₁,h₂⟩ := product z w
  rw [B,mul_assoc (r:ℂ),mul_assoc (r:ℂ)]
  by_cases h : z = w
  · subst w
    have ha := log_le_log (sub_pos.mpr hr1) (distance hr h₁)
    have hb := log_le_log (sub_pos.mpr hr1) (distance hr h₂)
    have hc : defect z * defect z ≤ defect z :=
      mul_le_of_le_one_right (defect_nonneg z) (defect_le z)
    rw [if_pos rfl,sub_self,norm_zero,log_zero]
    linarith [log_nonpos hr.le hr1.le,defect_le_G z,G_nonneg z]
  rw [if_neg h]
  have hne : ChebBernstein.J (u z) ≠ ChebBernstein.J (u w) := by rwa [J_u,J_u]
  obtain ⟨ha,hb⟩ := SweepInterval.separation (u_ne z) (u_ne w) hne
  have hc : 1 - conj (u z) * u w ≠ 0 :=
    norm_pos_iff.mp ((norm_pos_iff.mpr (sub_ne_zero.mpr ha)).trans_le
      (SweepMobius.disk_dist (u_le z) (u_le w)))
  have hd := SweepKernel.mobius h
  rw [log_mul (by norm_num) (norm_ne_zero_iff.mpr (u_ne w))] at hd
  unfold G at hd ⊢
  linarith [radial hr hr1 h₁ hc,radial hr hr1 h₂ hb]

#print axioms RadialKernel.bound
end RadialKernel
