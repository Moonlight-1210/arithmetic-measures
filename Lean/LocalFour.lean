import LocalFiveRoots
import LocalChord

/-! Four polynomial norm equalities exclude every residue in the field
with four elements, as well as the point at infinity. -/
noncomputable section
open Polynomial TraceRoots LocalChord
namespace LocalFour

variable {K : Type*} [NormedField K] [IsUltrametricDist K] {z : K}

lemma unit (h2 : ‖(2:K)‖ < 1)
    (hX : ‖aeval z (X : P)‖ = (m z)^(X : P).natDegree)
    (hh : ‖aeval z (C 2*X-1 : P)‖ = (m z)^(C 2*X-1 : P).natDegree) :
    ‖z‖ = 1 := by
  have hd : (C (2:ℤ)*X-1).natDegree = 1 := by compute_degree!
  rw [map_sub, map_mul, aeval_C, aeval_X, map_one, hd, pow_one] at hh
  norm_num at hh
  rw [aeval_X, natDegree_X, pow_one] at hX
  have hle := LocalChord.sub (2*z) 1
  rw [norm_mul, norm_one, hh, ← hX] at hle
  have hpos : 0 < ‖z‖ := hX.symm ▸ LocalChord.pos z
  have ht : ‖(2:K)‖ * ‖z‖ < ‖z‖ := mul_lt_of_lt_one_left hpos h2
  exact le_antisymm ((le_max_iff.mp hle).resolve_left ht.not_ge)
    ((LocalChord.one z).trans_eq hX.symm)

lemma quadratic (h2 : ‖(2:K)‖ < 1) (hz : ‖z‖ = 1)
    (hq : ‖aeval z LocalFive.q‖ = (m z)^LocalFive.q.natDegree) :
    ‖z^2 + z + 1‖ = 1 := by
  have hm : m z = 1 := by simp [m, hz]
  rw [hm, one_pow] at hq
  have he : aeval z LocalFive.q - (z^2 + z + 1) = 2*(2*z^2 - 3*z) := by
    simp only [LocalFive.q, map_add, map_sub, map_mul, map_pow, aeval_C, aeval_X, map_one]
    norm_num
    ring
  have h3 : ‖(3:K)‖ ≤ 1 := by
    simpa using IsUltrametricDist.norm_natCast_le_one K 3
  have hb : ‖2*z^2 - 3*z‖ ≤ 1 := by
    apply (LocalChord.sub _ _).trans
    rw [norm_mul, norm_mul, norm_pow, hz, one_pow, mul_one, mul_one]
    exact max_le h2.le h3
  have ht : ‖aeval z LocalFive.q - (z^2 + z + 1)‖ < 1 := by
    rw [he, norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) hb).trans_lt h2
  let a := aeval z LocalFive.q
  let b := z^2 + z + 1
  have hlo := IsUltrametricDist.norm_add_le_max (a-b) b
  rw [sub_add_cancel, show ‖a‖ = 1 from hq] at hlo
  have hhi := LocalChord.sub a (a-b)
  rw [sub_sub_cancel, show ‖a‖ = 1 from hq] at hhi
  exact le_antisymm (hhi.trans (max_le le_rfl ht.le)) ((le_max_iff.mp hlo).resolve_left ht.not_ge)

theorem avoid (h2 : ‖(2:K)‖ < 1)
    (hX : ‖aeval z (X : P)‖ = (m z)^(X : P).natDegree)
    (h1 : ‖aeval z (X-1 : P)‖ = (m z)^(X-1 : P).natDegree)
    (hh : ‖aeval z (C 2*X-1 : P)‖ = (m z)^(C 2*X-1 : P).natDegree)
    (hq : ‖aeval z LocalFive.q‖ = (m z)^LocalFive.q.natDegree) :
    ‖z‖ = 1 ∧ ‖z-1‖ = 1 ∧ ‖z^4-z‖ = 1 := by
  have hz := unit h2 hX hh
  have hm : m z = 1 := by simp [m, hz]
  rw [map_sub, aeval_X, map_one, hm, one_pow] at h1
  refine ⟨hz, h1, ?_⟩
  rw [show z^4-z = z*(z-1)*(z^2+z+1) by ring, norm_mul, norm_mul, hz, h1,
    quadratic h2 hz hq, one_mul, one_mul]

#print axioms unit
#print axioms quadratic
#print axioms avoid
end LocalFour

