import SweepBase
import SweepInterval

/-!
Quantitative Green comparison. The difference of the two squared disk
distances is the product of the radial defects. Taking logarithms recovers
at least one eighth of this product, also when one source is on the slit.
-/
noncomputable section
open Real SweepBase ChebBernstein
open scoped ComplexConjugate
namespace SweepKernel

variable {z w ζ : ℂ}

lemma log_gap {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ 2) :
    log a + (b^2-a^2)/8 ≤ log b := by
  have hb₀ := ha.trans_le hab
  have hh := log_le_sub_one_of_pos (div_pos (pow_pos ha 2) (pow_pos hb₀ 2))
  rw [log_div (pow_pos ha 2).ne' (pow_pos hb₀ 2).ne',log_pow,log_pow,
    le_sub_iff_add_le,le_div_iff₀ (pow_pos hb₀ 2)] at hh
  push_cast at hh
  have hb' : b^2 ≤ 4 := by nlinarith
  linarith [mul_nonneg (sub_nonneg.mpr hb') (sub_nonneg.mpr (log_le_log ha hab))]

lemma disk_identity (a b : ℂ) :
    ‖1 - conj a * b‖^2 - ‖a-b‖^2 = (1-‖a‖^2)*(1-‖b‖^2) := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_sub,
    Complex.normSq_sub, Complex.normSq_one, one_mul, map_mul (starRingEnd ℂ),
    starRingEnd_self_apply, Complex.normSq_mul, Complex.normSq_eq_norm_sq,
    Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, Complex.norm_conj]
  ring

lemma log_identity (h : z ≠ w) :
    log ‖z-w‖ - G z = log ‖u z-u w‖ + log ‖1-u z*u w‖ - log (4*‖u w‖) := by
  have hne : J (u z) ≠ J (u w) := by rwa [J_u,J_u]
  obtain ⟨h₁,h₂⟩ := SweepInterval.separation (u_ne z) (u_ne w) hne
  have he : ‖z-w‖ = ‖u z-u w‖ * ‖1-u z*u w‖ / ((4*‖u w‖)*‖u z‖) := by
    have hh := SweepInterval.J_diff (u_ne z) (u_ne w)
    rw [J_u,J_u] at hh
    rw [hh, norm_div, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat,
      norm_sub_rev (u z*u w) 1,mul_right_comm (4:ℝ)]
  have hz := norm_pos_iff.mpr (u_ne z)
  have hw := norm_pos_iff.mpr (u_ne w)
  have hl := norm_pos_iff.mpr (sub_ne_zero.mpr h₁)
  have hr := norm_pos_iff.mpr h₂
  rw [he,log_div (by positivity) (by positivity),log_mul hl.ne' hr.ne',
    log_mul (by positivity) hz.ne',G]
  ring

theorem mobius (h : z ≠ w) :
    log ‖z-w‖ - G z + defect z*defect w/8 ≤
      log ‖1 - conj (u z) * u w‖ + log ‖1 - u z*u w‖ - log (4*‖u w‖) := by
  have hu : u z ≠ u w := fun e => h (by rw [← J_u z,e,J_u])
  have hb : ‖1 - conj (u z) * u w‖ ≤ 2 := by
    apply (norm_sub_le _ _).trans
    rw [norm_one,norm_mul,Complex.norm_conj]
    linarith [mul_le_of_le_one_right (norm_nonneg (u z)) (u_le w),u_le z]
  have hh := log_gap (norm_pos_iff.mpr (sub_ne_zero.mpr hu))
    (SweepMobius.disk_dist (u_le z) (u_le w)) hb
  rw [disk_identity] at hh
  rw [log_identity h,defect,defect]
  linarith

theorem main (h : z ≠ w) :
    log ‖z-w‖ - G z + defect z*defect w/8 ≤
      G w - log 4 + log ‖1 - u z * conj (u w)‖ + log ‖1 - u z * u w‖ := by
  have he : ‖1 - conj (u z) * u w‖ = ‖1 - u z * conj (u w)‖ := by
    rw [← Complex.norm_conj (1 - conj (u z) * u w),map_sub,map_one,
      map_mul,starRingEnd_self_apply]
  have hh := mobius h
  rw [he,log_mul (by norm_num) (norm_ne_zero_iff.mpr (u_ne w))] at hh
  unfold G at hh ⊢
  linarith

theorem boundary (hζ : ‖ζ‖ = 1) (h : J ζ ≠ w) :
    log ‖J ζ-w‖ = G w - log 4 + log ‖ζ-u w‖ + log ‖1-ζ*u w‖ := by
  have hζ' : ζ ≠ 0 := norm_ne_zero_iff.mp (by rw [hζ]; norm_num)
  have hne : J ζ ≠ J (u w) := by rwa [J_u]
  obtain ⟨h₁,h₂⟩ := SweepInterval.separation hζ' (u_ne w) hne
  have he := (SweepInterval.log_identity hζ (u_ne w) (sub_ne_zero.mpr h₁) h₂).2
  rw [J_u,log_mul (by norm_num) (norm_ne_zero_iff.mpr (u_ne w))] at he
  unfold G
  linarith

#print axioms mobius
#print axioms main
#print axioms SweepKernel.boundary
end SweepKernel
