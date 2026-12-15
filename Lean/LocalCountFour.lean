import LocalCountTwo
import LocalDichotomy
import LocalDiscrete

/-! A charge of log(√2) on every root of local degree at most two.
The test set consists of the three rational anchors and the quadratic
whose two roots account for the two remaining finite residues. -/
noncomputable section
open Polynomial TraceNormalize TraceRoots LocalPadic LocalChord Real
open LocalScreen (two)
open LocalDichotomy (tests)
open LocalCountTwo (row row_nn)
open scoped Classical

namespace LocalCountFour

def small (z : ℂ_[2]) : Prop :=
  ∃ Q : Polynomial ℚ_[2], Q ≠ 0 ∧ Q.natDegree ≤ 2 ∧ aeval z Q = 0

def k (R : P) : ℕ := ((LocalPlaces.roots R two).filter small).card

section
variable {L : Type*} [NormedField L] [IsUltrametricDist L]

lemma upper (z : L) (p : P) : ‖aeval z p‖ ≤ (m z)^p.natDegree := by
  have hp := pow_nonneg (LocalChord.pos z).le p.natDegree
  rw [aeval_eq_sum_range]
  suffices h : ∀ s : Finset ℕ, s ⊆ Finset.range (p.natDegree+1) →
      ‖∑ i ∈ s, p.coeff i • z ^ i‖ ≤ (m z)^p.natDegree from h _ (Finset.Subset.refl _)
  intro s
  induction s using Finset.induction_on with
  | empty => simp [hp]
  | insert i s hi ih =>
    intro hs
    obtain ⟨hi',hs'⟩ := Finset.insert_subset_iff.mp hs
    rw [Finset.sum_insert hi]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ (ih hs'))
    rw [zsmul_eq_mul,norm_mul,norm_pow]
    refine (mul_le_of_le_one_left (pow_nonneg (norm_nonneg _) _)
      (IsUltrametricDist.norm_intCast_le_one _ _)).trans ?_
    exact (pow_le_pow_left₀ (norm_nonneg _) (LocalChord.norm_le z) _).trans
      (pow_le_pow_right₀ (LocalChord.one z) (Nat.le_of_lt_succ (Finset.mem_range.mp hi')))

lemma strict [CharZero L] (z : L) (h2 : ‖(2:L)‖ < 1)
    (hn : ¬(‖z‖ = 1 ∧ ‖z^4-z‖ = 1)) :
    ∃ p ∈ tests, ‖eval z (p.map (Int.castRingHom L))‖ < (m z)^p.natDegree := by
  by_contra! h
  have he (p : P) (hp : p ∈ tests) : ‖aeval z p‖ = (m z)^p.natDegree := by
    refine le_antisymm (upper z p) ?_
    rw [← eval_map_algebraMap]
    exact h p hp
  obtain ⟨h₀,_,h₄⟩ := LocalFour.avoid h2 (he X (by simp [tests]))
    (he (X-1) (by simp [tests])) (he (C 2*X-1) (by simp [tests]))
    (he LocalFive.q (by simp [tests]))
  exact hn ⟨h₀,h₄⟩
end

theorem gap (p : Nat.Primes) {D : ℕ} {z : K p}
    (hq : ∃ Q : Polynomial ℚ_[p.val], Q ≠ 0 ∧ Q.natDegree ≤ D ∧ aeval z Q = 0)
    (f : P) (hlt : ‖aeval z f‖ < (m z)^f.natDegree) :
    (‖aeval z f‖ / (m z)^f.natDegree)^D ≤ 1 / (p.val:ℝ) := by
  let E := IntermediateField.adjoin ℚ_[p.val] ({z} : Set (K p))
  have hz : z ∈ E := IntermediateField.mem_adjoin_simple_self _ _
  have hf : aeval z f ∈ E := by
    rw [aeval_eq_sum_range]
    exact sum_mem fun i _ => zsmul_mem (pow_mem hz i) _
  rcases le_or_gt ‖z‖ 1 with h|h
  · rw [m,max_eq_left h,one_pow] at hlt ⊢
    rw [div_one]
    exact LocalDiscrete.bound p hq hf hlt
  rw [m,max_eq_right h.le] at hlt ⊢
  rw [← norm_pow,← norm_div]
  apply LocalDiscrete.bound p hq (div_mem hf (pow_mem hz _))
  rw [norm_div,norm_pow,div_lt_one (pow_pos (zero_lt_one.trans h) _)]
  exact hlt

variable {z : ℂ_[2]} {R : P}

theorem cover (h : small z) :
    ∃ p ∈ tests, ‖aeval z p‖ ≤ (1 / sqrt 2) * (m z)^p.natDegree := by
  have h2 : ‖(2:ℂ_[2])‖ < 1 := by
    have he := LocalPadic.norm_prime 2
    norm_num at he
    linarith
  have hn : ¬(‖z‖ = 1 ∧ ‖z^4-z‖ = 1) := by
    obtain ⟨Q,hQ,hd,he⟩ := h
    exact fun hu => hd.not_gt (LocalUnramified.degree hu.1 hu.2 hQ he)
  obtain ⟨p,hp,hl⟩ := strict z h2 hn
  have he : algebraMap ℤ ℂ_[2] = Int.castRingHom ℂ_[2] := Subsingleton.elim _ _
  rw [← he,eval_map_algebraMap] at hl
  have hh := Real.sqrt_le_sqrt (gap two (D:=2) (z:=z) h p hl)
  have ht := pow_pos (LocalChord.pos z) p.natDegree
  rw [Real.sqrt_sq (div_nonneg (norm_nonneg _) ht.le),
    Real.sqrt_div zero_le_one,Real.sqrt_one] at hh
  refine ⟨p,hp,(div_le_iff₀ ht).mp ?_⟩
  simpa only [two,Nat.cast_ofNat] using hh

theorem point (hR : Factor R) (hd : 2 < R.natDegree)
    (hz : z ∈ LocalPlaces.roots R two) (hs : small z) :
    log (sqrt 2) ≤ ∑ p ∈ tests, row z p := by
  obtain ⟨p,hp,he⟩ := cover hs
  have hf := LocalDichotomy.low p hp
  refine le_trans ?_ (Finset.single_le_sum (fun a _ => row_nn z a) hp)
  apply LocalCharge.lower_cast (K two) hR hf.1.factor
    (LocalScreen.different hd hf.2) (by positivity) z hz
  have hh : algebraMap ℤ ℂ_[2] = Int.castRingHom ℂ_[2] := Subsingleton.elim _ _
  rwa [← eval_map_algebraMap,hh] at he

theorem local_bound (hR : Factor R) (hd : 2 < R.natDegree) :
    (k R : ℝ) * log (sqrt 2) ≤ ∑ p ∈ tests, LocalResultant.term R p two := by
  rw [k, ← nsmul_eq_mul, ← Finset.sum_const]
  have hsum : (∑ z ∈ LocalPlaces.roots R two, ∑ p ∈ tests, row z p) =
      ∑ p ∈ tests, LocalResultant.term R p two := by
    rw [Finset.sum_comm]
    rfl
  rw [← hsum]
  refine le_trans (Finset.sum_le_sum ?_) (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.filter_subset _ _) (fun z _ _ => Finset.sum_nonneg fun p _ => row_nn z p))
  intro z hz
  exact point hR hd (Finset.mem_filter.mp hz).1 (Finset.mem_filter.mp hz).2

theorem bound (hR : Factor R) (hd : 2 < R.natDegree) :
    (k R : ℝ) * log (sqrt 2) ≤
      ∑ p ∈ tests, log |((resultant R p R.natDegree p.natDegree : ℤ):ℝ)| := by
  refine (local_bound hR hd).trans (Finset.sum_le_sum fun p hp => ?_)
  have hf := LocalDichotomy.low p hp
  simpa only [Finset.sum_singleton] using
    LocalCharge.sum hR hf.1.factor (LocalScreen.different hd hf.2) {two}

#print axioms point
#print axioms local_bound
#print axioms bound
#print axioms upper
#print axioms gap
#print axioms cover
end LocalCountFour
