import LocalLiftFactor
import LocalFermat
import LocalCharge
import LocalBump

/-! At p dividing M the chosen polynomial is small throughout
the homogeneous residue neighbourhood determined by X^n-X. -/
noncomputable section
open Real Polynomial TraceNormalize TraceRoots LocalChord LocalPadic LocalLift
open scoped Classical
namespace LocalLiftNorm

variable {M l n : ℕ}

lemma multiple (p : Nat.Primes) (hm : p.val ∣ M) :
    ‖(M:K p)‖ ≤ 1/(p.val:ℝ) := by
  obtain ⟨r,rfl⟩ := hm
  rw [Nat.cast_mul,norm_mul,one_div,← LocalPadic.norm_prime]
  exact mul_le_of_le_one_right (norm_nonneg _)
    (IsUltrametricDist.norm_natCast_le_one (K p) r)

theorem bound {F : Type*} [NormedField F] [IsUltrametricDist F] [Algebra ℤ F]
    {z : F} {r : ℝ} (hM : 0 < M) (hn : 2 ≤ n)
    (hm : ‖(M:F)‖ ≤ r) (hs : ‖z^n-z‖ ≤ r * m z ^ (n+1)) :
    ‖aeval z (poly M l n)‖ ≤ r * m z ^ (poly M l n).natDegree := by
  have he : aeval z (poly M l n) =
      (M:F) * (((l:F)+1)*z^(n+1) - (l:F)) + (l:F)*(z^n-z) := by
    simp only [poly,map_sub,map_add,map_mul,map_pow,aeval_X,aeval_C]
    push_cast
    ring
  have hl := IsUltrametricDist.norm_natCast_le_one F l
  have h₁ : ‖(l:F)+1‖ ≤ 1 :=
    (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hl norm_one.le)
  rw [he,LocalLift.degree hM hn]
  apply (IsUltrametricDist.norm_add_le_max _ _).trans
  rw [norm_mul,norm_mul]
  refine max_le (mul_le_mul hm ?_ (norm_nonneg _) ((norm_nonneg _).trans hm))
    ((mul_le_of_le_one_left (norm_nonneg _) hl).trans hs)
  apply (LocalChord.sub _ _).trans
  rw [norm_mul,norm_pow]
  exact max_le ((mul_le_of_le_one_left (by positivity) h₁).trans
    (pow_le_pow_left₀ (norm_nonneg _) (LocalChord.norm_le z) _))
    (hl.trans (one_le_pow₀ (one z)))

theorem local_count {R : P} (hR : Factor R) (hM : 0 < M) (hl : l.Prime)
    (hnd : ¬l ∣ M) (hn : 2 ≤ n) (hne : R ≠ poly M l n) (p : Nat.Primes)
    (hm : p.val ∣ M) (hd : p.val - 1 ∣ n - 1) :
    (LocalLayers.k R p:ℝ) * log (p.val:ℝ) ≤ LocalResultant.term R (poly M l n) p := by
  have ht : 0 < (p.val:ℝ) := Nat.cast_pos.mpr p.property.pos
  apply LocalCharge.bound hR (factor hM hl hnd hn) hne p
    (LocalResidue.inside (LocalPlaces.roots R p)) (Finset.filter_subset _ _) ht
  intro z hz
  exact bound hM hn (multiple p hm) (LocalFermat.small p hn hd (Finset.mem_filter.mp hz).2)

theorem force (hM : 0 < M) (hl : l.Prime) (hnd : ¬l ∣ M) (hn : 2 ≤ n)
    (T : ℝ) :
    ∃ (a A : ℝ) (k : ℕ), a ∈ ChebUnit.I ∧ 0 < A ∧
    T < SweepExceptional.deficit (LocalBump.bump a A k) (poly M l n) := by
  obtain ⟨x,hx,he⟩ := root hM hl hnd hn
  obtain ⟨A,k,ha,ht⟩ := LocalBump.force_bump (factor hM hl hnd hn) hx
    (mem_aroots.mp (Multiset.mem_toFinset.mp he)).2 T
  exact ⟨x,A,k,hx,ha,ht⟩

#print axioms multiple
#print axioms bound
#print axioms local_count
#print axioms force
end LocalLiftNorm
