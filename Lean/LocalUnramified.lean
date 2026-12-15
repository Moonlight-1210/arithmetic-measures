import LocalBinary

/-!
Exclusion of local factors of degree at most two. Over the 2-adic
rationals, a unit whose residue is not in the field with four
elements has 1,z,z² as an orthonormal family. The argument works
without requiring z itself to be algebraic.
-/
noncomputable section
open Polynomial LocalResidue IsUltrametricDist
namespace LocalUnramified

local notation "ι" => algebraMap ℚ_[2] ℂ_[2]

variable {z : ℂ_[2]}

lemma reduce {a : ℚ_[2]} (ha : ‖a‖ ≤ 1) :
    ∃ x : ℂ_[2], (x=0 ∨ x=1) ∧ ‖ι a - x‖ < 1 := by
  let b : ℤ_[2] := ⟨a,ha⟩
  have hall : ∀ v : ZMod (2^1), v = 0 ∨ v = 1 := by decide
  rcases hall (PadicInt.toZModPow 1 b) with h|h
  · have he := residue (x:=b) (y:=0) (n:=1) (h.trans (map_zero _).symm)
    rw [PadicInt.coe_zero,sub_zero] at he
    refine ⟨0,Or.inl rfl,?_⟩
    rw [sub_zero,LocalResidue.norm_map]
    exact he.trans_lt (by norm_num)
  have he := residue (x:=b) (y:=1) (n:=1) (h.trans (map_one _).symm)
  rw [PadicInt.coe_one] at he
  refine ⟨1,Or.inr rfl,?_⟩
  rw [← map_one ι,← map_sub,LocalResidue.norm_map]
  exact he.trans_lt (by norm_num)

theorem not_rational (hz : ‖z‖ = 1) (h₁ : ‖z-1‖ = 1) : ¬ rational 2 z := by
  rintro ⟨a,rfl⟩
  obtain ⟨x,hx,h⟩ := reduce (a:=a) (by rw [← LocalResidue.norm_map a,hz])
  rcases hx with rfl|rfl
  · rw [sub_zero,hz] at h
    exact lt_irrefl _ h
  exact h₁.not_lt h

theorem not_range (hz : ‖z‖ = 1) (h₁ : ‖z-1‖ = 1) : z ∉ Set.range ι :=
  not_rational hz h₁

private lemma unit_shift {x : ℂ_[2]} (h : ‖x-1‖ = 1) : ‖x+1‖ = 1 := by
  have ht : ‖(2 : ℂ_[2])‖ < 1 := by
    have hu := LocalPadic.norm_prime 2
    norm_num at hu
    linarith
  have hu := norm_add_le_max (x-1) 2
  rw [show x-1+2=x+1 by ring,h,max_eq_left ht.le] at hu
  apply le_antisymm hu
  have hv := LocalChord.sub (x+1) 2
  rw [show x+1-2=x-1 by ring,h] at hv
  exact (le_max_iff.mp hv).resolve_right ht.not_ge

theorem residues (hz : ‖z‖ = 1) (h₄ : ‖z^4-z‖ = 1) :
    ‖z-1‖ = 1 ∧ ‖z+1‖ = 1 ∧ ‖z^2+1‖ = 1 ∧ ‖z^2+z‖ = 1 ∧ ‖z^2+z+1‖ = 1 := by
  have h₁ : ‖z-1‖ ≤ 1 := (LocalChord.sub z 1).trans (by rw [hz,norm_one,max_self])
  have h₂ : ‖z^2+z‖ ≤ 1 :=
    (norm_add_le_max _ _).trans (by rw [norm_pow,hz,one_pow,max_self])
  have h₃ : ‖z^2+z+1‖ ≤ 1 :=
    (norm_add_le_max _ _).trans (max_le h₂ (norm_one.le))
  rw [show z^4-z=z*(z-1)*(z^2+z+1) by ring,norm_mul,norm_mul,hz,one_mul] at h₄
  have h : ‖z-1‖ = 1 := le_antisymm h₁
    (h₄.ge.trans (mul_le_of_le_one_right (norm_nonneg _) h₃))
  have hh := unit_shift h
  rw [h,one_mul] at h₄
  refine ⟨h,hh,unit_shift ?_,?_,h₄⟩
  · rw [show z^2-1=(z-1)*(z+1) by ring,norm_mul,h,hh,one_mul]
  rw [show z^2+z=z*(z+1) by ring,norm_mul,hz,hh,one_mul]

lemma small {a b c : ℚ_[2]} (hz : ‖z‖ = 1) (h₄ : ‖z^4-z‖ = 1)
    (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (hc : ‖c‖ ≤ 1)
    (he : ‖ι a*z^2 + ι b*z + ι c‖ < 1) :
    ‖a‖ < 1 ∧ ‖b‖ < 1 ∧ ‖c‖ < 1 := by
  obtain ⟨x,hx,hx'⟩ := reduce ha
  obtain ⟨y,hy,hy'⟩ := reduce hb
  obtain ⟨t,ht,ht'⟩ := reduce hc
  have hd : ‖(ι a-x)*z^2 + (ι b-y)*z + (ι c-t)‖ < 1 := by
    refine (norm_add_le_max _ _).trans_lt (max_lt ?_ ht')
    refine (norm_add_le_max _ _).trans_lt (max_lt ?_ ?_)
    · rwa [norm_mul,norm_pow,hz,one_pow,mul_one]
    rwa [norm_mul,hz,mul_one]
  have hs : ‖x*z^2+y*z+t‖ < 1 := by
    rw [show x*z^2+y*z+t =
      (ι a*z^2 + ι b*z + ι c) - ((ι a-x)*z^2 + (ι b-y)*z + (ι c-t)) by ring]
    exact (LocalChord.sub _ _).trans_lt (max_lt he hd)
  obtain ⟨_,h₁,h₂,h₃,h₅⟩ := residues hz h₄
  rcases hx with rfl|rfl <;> rcases hy with rfl|rfl <;> rcases ht with rfl|rfl <;>
    simp only [zero_mul,one_mul,zero_add,add_zero,norm_one,h₁,h₂,h₃,h₅,norm_pow,
      hz,one_pow,lt_self_iff_false] at hs
  · simpa only [sub_zero,LocalResidue.norm_map] using And.intro hx' (And.intro hy' ht')

/-- The norm is exactly the largest coefficient norm, for arbitrary
2-adic rational coefficients. -/
theorem isometry (hz : ‖z‖ = 1) (h₄ : ‖z^4-z‖ = 1) (a b c : ℚ_[2]) :
    ‖ι a*z^2 + ι b*z + ι c‖ = max (max ‖a‖ ‖b‖) ‖c‖ := by
  apply le_antisymm
  · refine (norm_add_le_max _ _).trans (max_le_max ?_ (LocalResidue.norm_map c).le)
    refine (norm_add_le_max _ _).trans ?_
    rw [norm_mul,norm_mul,norm_pow,hz,one_pow,mul_one,mul_one,
      LocalResidue.norm_map,LocalResidue.norm_map]
  obtain ⟨t,ht⟩ : ∃ t : ℚ_[2], max (max ‖a‖ ‖b‖) ‖c‖ = ‖t‖ := by
    rcases max_choice (max ‖a‖ ‖b‖) ‖c‖ with h|h
    · rcases max_choice ‖a‖ ‖b‖ with h'|h'
      · exact ⟨a,h.trans h'⟩
      exact ⟨b,h.trans h'⟩
    exact ⟨c,h⟩
  rw [ht]
  by_contra! h
  have ht0 := (norm_nonneg _).trans_lt h
  obtain ⟨⟨ha,hb⟩,hc⟩ := (max_le_iff.mp ht.le).imp_left max_le_iff.mp
  have bound {x : ℚ_[2]} (hx : ‖x‖ ≤ ‖t‖) : ‖x/t‖ ≤ 1 :=
    (norm_div x t).trans_le ((div_le_one ht0).mpr hx)
  have hh : ‖ι (a/t)*z^2 + ι (b/t)*z + ι (c/t)‖ < 1 := by
    rw [map_div₀,map_div₀,map_div₀,div_mul_eq_mul_div,div_mul_eq_mul_div,
      ← add_div,← add_div,norm_div,LocalResidue.norm_map,div_lt_one ht0]
    exact h
  obtain ⟨h₁,h₂,h₃⟩ := small hz h₄ (bound ha) (bound hb) (bound hc) hh
  rw [norm_div, div_lt_one ht0] at h₁ h₂ h₃
  exact ht.ge.not_gt (max_lt (max_lt h₁ h₂) h₃)

theorem quadratic (hz : ‖z‖ = 1) (h₄ : ‖z^4-z‖ = 1) {a b c : ℚ_[2]}
    (he : ι a*z^2 + ι b*z + ι c = 0) : a = 0 ∧ b = 0 ∧ c = 0 := by
  have h := isometry hz h₄ a b c
  rw [he,norm_zero] at h
  obtain ⟨⟨ha,hb⟩,hc⟩ := (max_le_iff.mp h.ge).imp_left max_le_iff.mp
  exact ⟨norm_le_zero_iff.mp ha,norm_le_zero_iff.mp hb,norm_le_zero_iff.mp hc⟩

theorem degree (hz : ‖z‖ = 1) (h₄ : ‖z^4-z‖ = 1) {P : Polynomial ℚ_[2]}
    (hp : P ≠ 0) (he : aeval z P = 0) : 2 < P.natDegree := by
  by_contra! hd
  have hd' : P.natDegree < 3 := Nat.lt_succ_of_le hd
  rw [aeval_eq_sum_range' hd'] at he
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,Algebra.smul_def,
    pow_zero,mul_one,pow_one] at he
  obtain ⟨ha,hb,hc⟩ := quadratic hz h₄ (a:=P.coeff 2) (b:=P.coeff 1) (c:=P.coeff 0)
    (by rw [add_comm,add_comm (ι (P.coeff 2)*z^2),← add_assoc]; exact he)
  apply hp
  rw [P.as_sum_range_C_mul_X_pow' hd']
  simp [Finset.sum_range_succ,ha,hb,hc]

theorem extension (hz : ‖z‖ = 1) (h₄ : ‖z^4-z‖ = 1)
    (E : IntermediateField ℚ_[2] ℂ_[2]) [FiniteDimensional ℚ_[2] E] (he : z ∈ E) :
    2 < Module.finrank ℚ_[2] E := by
  let x : E := ⟨z,he⟩
  have hne : minpoly ℚ_[2] x ≠ 0 :=
    minpoly.ne_zero (Algebra.IsIntegral.isIntegral x)
  have hroot : aeval z (minpoly ℚ_[2] x) = 0 := by
    change aeval (E.val x) _ = 0
    rw [aeval_algHom_apply,minpoly.aeval,map_zero]
  exact (degree hz h₄ hne hroot).trans_le (minpoly.natDegree_le x)

#print axioms LocalUnramified.isometry
#print axioms LocalUnramified.quadratic
#print axioms LocalUnramified.degree
#print axioms LocalUnramified.extension

#print axioms LocalUnramified.not_range
#print axioms LocalUnramified.small
end LocalUnramified

