import CubicRoots
import CubicDisk
import SweepHeight

/-! Exact Green-height and logarithmic estimates for the cubic orbit. -/
noncomputable section
open Real TraceRoots SweepBase SweepHeight CubicRoots
open scoped Classical ComplexConjugate
namespace CubicHeight

theorem upper : H p ≤ (log 83 + log 17 + 2*log (100/99))/3 := by
  obtain ⟨s,z,hr,hs,hs',ha,hb,hc,hd⟩ := CubicRoots.roots
  have h₁ : (s:ℂ) ≠ z := by
    intro he
    have hi := congrArg Complex.im he
    simp only [Complex.ofReal_im] at hi
    linarith
  have h₂ : (s:ℂ) ≠ conj z := by
    intro he
    have hi := congrArg Complex.im he
    simp only [Complex.ofReal_im,Complex.conj_im] at hi
    linarith
  have h₃ : z ≠ conj z := by
    intro he
    have hi := congrArg Complex.im he
    rw [Complex.conj_im] at hi
    linarith
  have hx := log_le_log (by norm_num) (CubicDisk.real hs hs').1
  have hy := log_le_log (by norm_num) (CubicDisk.bounds ha hb hc hd).1
  rw [one_div,log_inv] at hx
  rw [show (99:ℝ)/100 = (100/99)⁻¹ by norm_num,log_inv] at hy
  have hl : logLead p = log 83 := by
    rw [logLead,CubicRoots.lead]
    norm_num
  rw [H,hl,CubicRoots.degree,hr,Finset.sum_insert (by simp [h₁,h₂]),
    Finset.sum_insert (by simp [h₃]),Finset.sum_singleton,Nat.cast_ofNat]
  simp only [G,CubicDisk.conjugate hc,Complex.norm_conj]
  linarith

theorem strict : 2*((log 83 + log 17 + 2*log (100/99))/3) +
    (2 * (log (11/10) + 4 * log (17/15) + 2 * log 2 + 2 * log (1/8000)) -
      9 * log 4) / (3:ℝ)^2 < 0 := by
  have h : (83:ℝ)^3 * 17^3 * (100/99)^6 * (11/10) * (17/15)^4 *
      2^2 * (1/8000)^2 < 2^9 := by norm_num
  have hl := log_lt_log (by positivity) h
  simp (disch := positivity) only [log_mul,log_pow,Nat.cast_ofNat] at hl
  have h₄ : log 4 = 2*log 2 := by
    rw [show (4:ℝ) = 2^2 by norm_num,log_pow,Nat.cast_ofNat]
  linarith

#print axioms upper
#print axioms strict
end CubicHeight

