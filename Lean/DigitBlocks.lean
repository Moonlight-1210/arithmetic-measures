import SweepKernel

/-!
The ordered disk factors for a real root and conjugate pairs. Each
lower bound retains an exact formula for its nonnegative remainder.
The reflected preimage is used directly, including on the unit circle.
-/
noncomputable section
open SweepBase ChebBernstein
open scoped ComplexConjugate
namespace DigitBlocks

lemma difference {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) :
    16 * ‖a‖^2 * ‖b‖^2 * ‖J a-J b‖^2 = ‖a-b‖^2 * ‖1-a*b‖^2 := by
  have h := congrArg norm ((div_eq_iff
    (show 4*a*b ≠ 0 from mul_ne_zero (mul_ne_zero (by norm_num) ha) hb)).mp
      (SweepInterval.J_diff ha hb).symm)
  rw [norm_mul,norm_sub_rev (a*b) 1,norm_mul,norm_mul,norm_mul,Complex.norm_ofNat] at h
  rw [← mul_pow,h]
  ring

lemma mixed_eq (y z : ℂ) (hy : (u y).im = 0) :
    ‖1-u y*u z‖^4 = 16 * ‖u y‖^2 * ‖u z‖^2 * ‖y-z‖^2 +
      defect y * defect z * ‖1-u y*u z‖^2 := by
  have hd := difference (u_ne y) (u_ne z)
  rw [J_u,J_u] at hd
  have he : conj (u y) = u y := Complex.ext rfl (by rw [Complex.conj_im,hy,neg_zero])
  have hs := SweepKernel.disk_identity (u y) (u z)
  rw [he] at hs
  rw [hd,defect,defect,← hs]
  ring

theorem mixed (y z : ℂ) (hy : (u y).im = 0) :
    16 * ‖u y‖^2 * ‖u z‖^2 * ‖y-z‖^2 ≤ ‖1-u y*u z‖^4 := by
  rw [mixed_eq y z hy]
  exact le_add_of_nonneg_right (mul_nonneg
    (mul_nonneg (defect_nonneg y) (defect_nonneg z)) (sq_nonneg _))

lemma pair_eq (y z : ℂ) :
    ‖1-u y*u z‖^2 * ‖1-u y*conj (u z)‖^2 =
      16 * ‖u y‖^2 * ‖u z‖^2 * ‖y-conj z‖^2 +
        defect y * defect z * ‖1-u y*conj (u z)‖^2 := by
  have hj : J (conj (u z)) = conj z := by
    simpa [J,map_ofNat] using congrArg (conj : ℂ → ℂ) (J_u z)
  have hn : conj (u z) ≠ 0 := by
    rw [← norm_ne_zero_iff,Complex.norm_conj]
    exact norm_ne_zero_iff.mpr (u_ne z)
  have hd := difference (u_ne y) hn
  rw [J_u,hj,Complex.norm_conj] at hd
  have he : ‖1-conj (u y)*conj (u z)‖ = ‖1-u y*u z‖ := by
    rw [← Complex.norm_conj (1-u y*u z),map_sub,map_one,map_mul]
  have hs := SweepKernel.disk_identity (u y) (conj (u z))
  rw [he,Complex.norm_conj] at hs
  rw [hd,defect,defect,← hs]
  ring

theorem pair (y z : ℂ) :
    16 * ‖u y‖^2 * ‖u z‖^2 * ‖y-conj z‖^2 ≤
      ‖1-u y*u z‖^2 * ‖1-u y*conj (u z)‖^2 := by
  rw [pair_eq]
  exact le_add_of_nonneg_right (mul_nonneg
    (mul_nonneg (defect_nonneg y) (defect_nonneg z)) (sq_nonneg _))

theorem diagonal (y : ℂ) :
    ‖1-u y*u y‖ = 4 * ‖u y‖ * Real.sqrt (‖y‖*‖y-1‖) := by
  have hn := u_ne y
  have he : 16 * u y ^ 2 * (y * (y - 1)) = (1 - u y * u y)^2 := by
    conv_lhs => arg 2; rw [← J_u y]
    unfold J
    field_simp
    ring
  have h := congrArg norm he
  rw [norm_mul,norm_mul,norm_mul,norm_pow,norm_pow,Complex.norm_ofNat] at h
  apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [mul_pow,Real.sq_sqrt (by positivity),← h]
  ring

theorem real (y : ℂ) (_hy : (u y).im = 0) :
    ‖1-u y*u y‖ = 4 * ‖u y‖ * Real.sqrt (‖y‖*‖y-1‖) := diagonal y

#print axioms difference
#print axioms mixed_eq
#print axioms mixed
#print axioms pair_eq
#print axioms pair
#print axioms diagonal
#print axioms real
end DigitBlocks
