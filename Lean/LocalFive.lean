import ChebStrict
import ChebExceptional
import LocalFiveRoots

/-!
A degree-five witness gives a strict threshold above log(5)/2.
Its squared modulus is t^4(1-4t), where t=x(1-x). The difference
from 5^(-5) splits into a square and a polynomial with positive
coefficients. Strictness follows from the atomless dual certificate.
-/
noncomputable section
open Real Polynomial TraceRoots TraceNormalize ChebUnit ChebStability ChebExceptional
namespace LocalFive

def witness : P := X^2 * (1-X)^2 * (C 2*X-1)

lemma witness_degree : witness.natDegree = 5 := by
  unfold witness
  compute_degree!

lemma maximum {t : ℝ} (ht : 0 ≤ t) : t^4*(1-4*t) ≤ 1/3125 := by
  have he : 1/3125 - t^4*(1-4*t) =
      (1-5*t)^2 * (1+2*(5*t)+3*(5*t)^2+4*(5*t)^3) / 3125 := by ring
  rw [← sub_nonneg,he]
  positivity

lemma witness_bound {x : ℝ} (hx : x ∈ I) :
    ‖aeval (x:ℂ) witness‖^2 ≤ 1/3125 := by
  have he : aeval (x:ℂ) witness = ((x^2*(1-x)^2*(2*x-1) : ℝ):ℂ) := by
    simp only [witness,map_mul,map_sub,map_pow,aeval_C,aeval_X,map_one]
    norm_num
  rw [he,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  rw [show (x^2*(1-x)^2*(2*x-1))^2 = (x*(1-x))^4*(1-4*(x*(1-x))) by ring]
  exact maximum (mul_nonneg hx.1 (sub_nonneg.mpr hx.2))

theorem strict : log 5 / 2 < ChebValue.value I := by
  obtain ⟨x,hx,he⟩ := ChebStrict.strict_interval (show (0:ℝ) < 1 from zero_lt_one)
    (show 0 < witness.natDegree by rw [witness_degree]; decide)
  rw [witness_degree] at he
  have hh := (pow_lt_pow_left₀ he (exp_pos _).le (by decide : (2:ℕ) ≠ 0)).trans_le
    (witness_bound hx)
  have hl := log_lt_log (pow_pos (exp_pos _) 2) hh
  rw [log_pow,log_exp,show (1:ℝ)/3125 = (5^5:ℝ)⁻¹ by norm_num,log_inv,log_pow] at hl
  push_cast at hl
  linarith

theorem of_lead {R : P} (hR : Factor R) (hi : InUnit R)
    (hl : (R.leadingCoeff : ℝ)^2 ≤ 5^R.natDegree) : Low (fun _ => 0) R := by
  refine ⟨hR,hi,?_⟩
  rw [deficit,value_zero,sub_pos]
  apply lt_of_le_of_lt _ strict
  have hp : (0:ℝ) < R.natDegree := Nat.cast_pos.mpr hR.degree
  have ha : (0:ℝ) < R.leadingCoeff := Int.cast_pos.mpr hR.lead
  have hb := log_le_log (pow_pos ha 2) hl
  rw [log_pow,log_pow,Nat.cast_ofNat] at hb
  simp [orbitValue,field]
  rw [div_le_iff₀ hp,logLead,← Complex.ofReal_intCast,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos ha]
  linarith

theorem low : Low (fun _ => 0) q := by
  apply of_lead factor inside
  rw [lead,LocalFive.degree]
  norm_num

#print axioms low
#print axioms witness_bound
#print axioms strict
#print axioms of_lead
end LocalFive
