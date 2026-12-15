import CubicDisk
import RadialBase

/-!
Logarithmic bounds for the nine ordered pairs of a real point and a
nonreal conjugate pair. Reflection invariance reduces the estimates
to two diagonal terms and a mixed term.
-/
noncomputable section
open SweepBase RadialBase Real
open scoped Classical ComplexConjugate
namespace CubicPairs

variable {z w : ℂ}

lemma symm (z w : ℂ) : B 1 z w = B 1 w z := by
  have he : ‖1 - conj (u z)*u w‖ = ‖1 - conj (u w)*u z‖ := by
    rw [← Complex.norm_conj (1 - conj (u z)*u w),map_sub,map_one,map_mul,
      starRingEnd_self_apply,mul_comm]
  simp only [B,Complex.ofReal_one,one_mul,he,mul_comm (u z) (u w)]

lemma reflect (hc : 0 < z.im) (w : ℂ) : B 1 (conj z) w = B 1 z w := by
  simp only [B,CubicDisk.conjugate hc,starRingEnd_self_apply]
  rw [add_comm]

lemma log_estimate {v : ℂ} {t : ℝ} (hn : ‖v‖ < 1) (ht : 1 + ‖v‖ ≤ t) :
    log ‖1 - v‖ ≤ log t := by
  have hne : 1 - v ≠ 0 := sub_ne_zero.mpr fun e => by
    rw [← e,norm_one] at hn
    exact lt_irrefl _ hn
  apply log_le_log (norm_pos_iff.mpr hne)
  exact (norm_sub_le _ _).trans (by rwa [norm_one])

lemma product {t : ℝ} (hn : ‖u z‖ * ‖u w‖ < 1) (ht : 1 + ‖u z‖ * ‖u w‖ ≤ t) :
    B 1 z w ≤ 2 * log t - log 4 := by
  simp only [B,Complex.ofReal_one,one_mul,two_mul]
  gcongr ?_ - _
  exact add_le_add (log_estimate (by rwa [norm_mul,Complex.norm_conj])
    (by rwa [norm_mul,Complex.norm_conj])) (log_estimate (by rwa [norm_mul]) (by rwa [norm_mul]))

lemma diagonal (hn : ‖u z‖ < 1) (hb : 1 - ‖u z‖^2 ≤ 1/8000) :
    B 1 z z ≤ log (1/8000) + log 2 - log 4 := by
  have hh : ‖u z‖^2 < 1 := by nlinarith [norm_nonneg (u z)]
  have he : ‖1 - conj (u z) * u z‖ = 1 - ‖u z‖^2 := by
    rw [mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq,← Complex.ofReal_one,
      ← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (sub_pos.mpr hh)]
  simp only [B,Complex.ofReal_one,one_mul,he]
  have hm : ‖u z * u z‖ < 1 := by rwa [norm_mul,← sq]
  gcongr ?_ - _
  exact add_le_add (log_le_log (sub_pos.mpr hh) hb)
    (log_estimate hm (by linarith))

theorem upper {s : ℝ} (hs : -7/2 < s) (ht : s < -17/5) (ha : 1/2 < z.re)
    (hb : z.re < 3/5) (hc : 0 < z.im) (hd : z.im < 1/40000) :
    (∑ v ∈ ({(s:ℂ),z,conj z} : Finset ℂ), ∑ w ∈ ({(s:ℂ),z,conj z} : Finset ℂ),
      B 1 v w) ≤ 2 * (log (11/10) + 4 * log (17/15) + 2 * log 2 +
        2 * log (1/8000)) - 9 * log 4 := by
  have h₁ : (s:ℂ) ≠ z := fun e => by rw [← e,Complex.ofReal_im] at hc; exact lt_irrefl _ hc
  have h₂ : (s:ℂ) ≠ conj z := fun e => by
    have h := congrArg Complex.im e
    rw [Complex.ofReal_im,Complex.conj_im] at h
    linarith
  have h₃ : z ≠ conj z := fun e => by
    have h := congrArg Complex.im e
    rw [Complex.conj_im] at h
    linarith
  have h₄ : (s:ℂ) ∉ ({z,conj z} : Finset ℂ) := by simp [h₁,h₂]
  have h₅ : z ∉ ({conj z} : Finset ℂ) := by simp [h₃]
  have hr := (CubicDisk.real hs ht).2
  have hh : ‖u (s:ℂ)‖ * ‖u (s:ℂ)‖ ≤ 1/10 := by
    nlinarith [norm_nonneg (u (s:ℂ))]
  have hm : ‖u z‖ * ‖u (s:ℂ)‖ ≤ 2/15 :=
    (mul_le_of_le_one_left (norm_nonneg _) (u_le z)).trans hr
  have hrr := product (z:=(s:ℂ)) (w:=(s:ℂ)) (t:=11/10) (by linarith) (by linarith)
  have hzr := product (z:=z) (w:=(s:ℂ)) (t:=17/15) (by linarith) (by linarith)
  have hzz := diagonal (CubicDisk.lt hc) (CubicDisk.bounds ha hb hc hd).2
  simp only [Finset.sum_insert h₄,Finset.sum_insert h₅,Finset.sum_singleton,reflect hc]
  rw [symm (s:ℂ) z,symm (s:ℂ) (conj z),reflect hc]
  simp only [symm z (conj z),reflect hc]
  linarith only [hrr,hzr,hzz]

#print axioms symm
#print axioms reflect
#print axioms product
#print axioms diagonal
#print axioms upper
end CubicPairs
