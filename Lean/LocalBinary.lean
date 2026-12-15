import LocalResidue

/-!
The three rational anchors meet all the residue disks in the
projective line over the 2-adic rationals.
-/
noncomputable section
open LocalResidue LocalChord
namespace LocalBinary

lemma map_half : algebraMap ℚ_[2] ℂ_[2] (1/2) = 1/2 := by
  rw [map_div₀,map_one,map_ofNat]

lemma zero_color : color 2 0 0 = Sum.inl 0 := by
  have hh : ‖(0:ℚ_[2])‖ ≤ 1 := by simp
  have he : (⟨(0:ℚ_[2]),hh⟩ : ℤ_[2]) = (0:ℤ_[2]) := rfl
  rw [← map_zero (algebraMap ℚ_[2] ℂ_[2]),color_map,qColor,dif_pos hh,he,map_zero]

lemma one_color : color 2 0 1 = Sum.inl 1 := by
  have hh : ‖(1:ℚ_[2])‖ ≤ 1 := by simp
  have he : (⟨(1:ℚ_[2]),hh⟩ : ℤ_[2]) = (1:ℤ_[2]) := rfl
  rw [← map_one (algebraMap ℚ_[2] ℂ_[2]),color_map,qColor,dif_pos hh,he,map_one]

lemma half_color : color 2 0 (1/2) = Sum.inr 0 := by
  have hh : ¬‖(1/2:ℚ_[2])‖ ≤ 1 := by
    have ht : ‖(2:ℚ_[2])‖ = 1 / 2 := by
      simpa only [Nat.cast_ofNat,one_div] using Padic.norm_p (p:=2)
    rw [norm_div,norm_one,ht]
    norm_num
  have he := map_half.symm
  rw [he,color_map,qColor,dif_neg hh]
  apply congrArg Sum.inr
  have hu : ∀ v : ZMod (2^0), v = 0 := by decide
  exact hu _

theorem nearby {z : ℂ_[2]} (hz : rational 2 z) :
    chord z (some 0) ≤ 1/2 ∨ chord z (some 1) ≤ 1/2 ∨ chord z (some (1/2)) ≤ 1/2 := by
  have h {w : ℂ_[2]} (hw : rational 2 w) (he : color 2 0 z = color 2 0 w) :
      chord z (some w) ≤ 1/2 := by simpa using close 0 hz hw he
  have hall : ∀ i : Color 2 0, i = Sum.inl 0 ∨ i = Sum.inl 1 ∨ i = Sum.inr 0 := by decide
  rcases hall (color 2 0 z) with e|e|e
  · exact Or.inl (h ⟨0,map_zero _⟩ (e.trans zero_color.symm))
  · exact Or.inr (Or.inl (h ⟨1,map_one _⟩ (e.trans one_color.symm)))
  · exact Or.inr (Or.inr (h ⟨1/2,map_half⟩ (e.trans half_color.symm)))

theorem cover {z : ℂ_[2]} (hz : rational 2 z) :
    chord z (some 0) < 1 ∨ chord z (some 1) < 1 ∨ chord z (some (1/2)) < 1 := by
  have h : (1:ℝ)/2 < 1 := by norm_num
  exact (nearby hz).imp (fun he => he.trans_lt h)
    (fun hd => hd.imp (fun he => he.trans_lt h) (fun he => he.trans_lt h))

#print axioms LocalBinary.nearby
#print axioms LocalBinary.cover
end LocalBinary

