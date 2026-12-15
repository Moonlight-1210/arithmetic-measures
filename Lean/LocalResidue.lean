import LocalPadic
import LocalChord
import Mathlib.NumberTheory.Padics.RingHoms

/-!
Residue disks of the projective line over the p-adic rationals.
At depth n+1, points of norm at most one use the ordinary residue
modulo p^(n+1). Larger points use the residue of 1/(p z) modulo p^n.
The two charts give a disjoint cover with (p+1)p^n colors.
-/
noncomputable section
open Real LocalChord
open scoped Classical
namespace LocalResidue

abbrev Color (p n : ℕ) := ZMod (p^(n+1)) ⊕ ZMod (p^n)

def rational (p : ℕ) [Fact p.Prime] (z : ℂ_[p]) : Prop :=
  ∃ x : ℚ_[p], algebraMap ℚ_[p] ℂ_[p] x = z

variable {p : ℕ} [hp : Fact p.Prime]

lemma norm_map (x : ℚ_[p]) : ‖algebraMap ℚ_[p] ℂ_[p] x‖ = ‖x‖ :=
  PadicComplex.norm_extends' p x

lemma integral_inv {x : ℚ_[p]} (hx : 1 < ‖x‖) : ‖x⁻¹ / (p:ℚ_[p])‖ ≤ 1 := by
  have he := Padic.norm_lt_pow_iff_norm_le_pow_sub_one x⁻¹ 0
  rw [zpow_zero,zero_sub,zpow_neg,zpow_one] at he
  have hl := he.mp (by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ hx)
  have hpos : 0 < (p:ℝ) := Nat.cast_pos.mpr hp.out.pos
  rw [norm_div,Padic.norm_p]
  exact (div_le_one (inv_pos.mpr hpos)).mpr hl

def qColor (n : ℕ) (x : ℚ_[p]) : Color p n :=
  if h : ‖x‖ ≤ 1 then Sum.inl (PadicInt.toZModPow (n+1) ⟨x,h⟩)
  else Sum.inr (PadicInt.toZModPow n ⟨x⁻¹ / (p:ℚ_[p]),integral_inv (lt_of_not_ge h)⟩)

def color (p : ℕ) [Fact p.Prime] (n : ℕ) (z : ℂ_[p]) : Color p n :=
  qColor n (Function.invFun (algebraMap ℚ_[p] ℂ_[p]) z)

lemma color_map (n : ℕ) (x : ℚ_[p]) : color p n (algebraMap ℚ_[p] ℂ_[p] x) = qColor n x := by
  unfold color
  rw [Function.leftInverse_invFun (algebraMap ℚ_[p] ℂ_[p]).injective x]

lemma residue {n : ℕ} {x y : ℤ_[p]}
    (he : PadicInt.toZModPow n x = PadicInt.toZModPow n y) :
    ‖(x:ℚ_[p])-(y:ℚ_[p])‖ ≤ 1 / (p:ℝ)^n := by
  have hm : x-y ∈ RingHom.ker (PadicInt.toZModPow n) := by
    rw [RingHom.mem_ker,map_sub,he,sub_self]
  rw [PadicInt.ker_toZModPow,← PadicInt.norm_le_pow_iff_mem_span_pow,
    PadicInt.norm_def,PadicInt.coe_sub,zpow_neg,zpow_natCast,← one_div] at hm
  exact hm

theorem qclose {x y : ℚ_[p]} (n : ℕ) (he : qColor n x = qColor n y) :
    chord x (some y) ≤ 1 / (p:ℝ)^(n+1) := by
  unfold qColor at he
  rw [chord,m,m]
  split_ifs at he with hx hy hy
  · rw [max_eq_left hx,max_eq_left hy,one_mul,div_one]
    exact residue (Sum.inl.inj he)
  have hx' := lt_of_not_ge hx
  have hy' := lt_of_not_ge hy
  have hnx := norm_pos_iff.mp (zero_lt_one.trans hx')
  have hny := norm_pos_iff.mp (zero_lt_one.trans hy')
  have hb : ‖x⁻¹ / (p:ℚ_[p]) - y⁻¹ / (p:ℚ_[p])‖ ≤ 1 / (p:ℝ)^n :=
    residue (Sum.inr.inj he)
  rw [max_eq_right hx'.le,max_eq_right hy'.le]
  rw [div_sub_div_same,norm_div,Padic.norm_p,inv_sub_inv hnx hny,norm_div,norm_mul,
    norm_sub_rev y x] at hb
  have hpos : 0 < (p:ℝ) := Nat.cast_pos.mpr hp.out.pos
  rw [div_le_iff₀ (inv_pos.mpr hpos)] at hb
  rw [pow_succ,← div_div (1:ℝ) ((p:ℝ)^n),div_eq_mul_inv (1/(p:ℝ)^n)]
  exact hb

theorem close (n : ℕ) {z w : ℂ_[p]} (hz : rational p z) (hw : rational p w)
    (he : color p n z = color p n w) : chord z (some w) ≤ 1 / (p:ℝ)^(n+1) := by
  obtain ⟨x,rfl⟩ := hz
  obtain ⟨y,rfl⟩ := hw
  rw [color_map,color_map] at he
  rw [chord,m,m,← map_sub,norm_map,norm_map,norm_map]
  exact qclose n he

def inside (S : Finset ℂ_[p]) := S.filter (rational p)

def slice (S : Finset ℂ_[p]) (n : ℕ) (i : Color p n) :=
  (inside S).filter (fun z => color p n z = i)

lemma subset (S : Finset ℂ_[p]) (n : ℕ) (i : Color p n) : slice S n i ⊆ S :=
  (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)

lemma disjoint (S : Finset ℂ_[p]) (n : ℕ) :
    ((Finset.univ : Finset (Color p n)) : Set (Color p n)).PairwiseDisjoint (slice S n) := by
  intro i _ j _ h
  apply Finset.disjoint_left.mpr
  intro z hi hj
  exact h ((Finset.mem_filter.mp hi).2.symm.trans (Finset.mem_filter.mp hj).2)

lemma size (S : Finset ℂ_[p]) (n : ℕ) :
    ∑ i : Color p n, (slice S n i).card = (inside S).card := by
  unfold slice
  rw [Finset.sum_card_fiberwise_eq_card_filter]
  simp

lemma count (p : ℕ) [Fact p.Prime] (n : ℕ) :
    (Finset.univ : Finset (Color p n)).card = (p+1)*p^n := by
  rw [Finset.card_univ,Fintype.card_sum,ZMod.card,ZMod.card,pow_succ]
  ring

lemma diam (S : Finset ℂ_[p]) (n : ℕ) (i : Color p n)
    (z : ℂ_[p]) (hz : z ∈ slice S n i) (w : ℂ_[p]) (hw : w ∈ slice S n i) :
    chord z (some w) ≤ exp (-(((n:ℝ)+1)*log p)) := by
  obtain ⟨hz',hz''⟩ := Finset.mem_filter.mp hz
  obtain ⟨hw',hw''⟩ := Finset.mem_filter.mp hw
  have hpos : 0 < (p:ℝ) := Nat.cast_pos.mpr hp.out.pos
  rw [exp_neg,← Nat.cast_succ,exp_nat_mul,exp_log hpos,← one_div]
  exact close n (Finset.mem_filter.mp hz').2 (Finset.mem_filter.mp hw').2
    (hz''.trans hw''.symm)

#print axioms LocalResidue.close
#print axioms LocalResidue.disjoint
#print axioms LocalResidue.size
#print axioms LocalResidue.count
#print axioms LocalResidue.diam
end LocalResidue

