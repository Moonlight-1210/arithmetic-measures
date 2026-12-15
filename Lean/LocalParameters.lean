import LocalPadic

/-! A simultaneous choice of an auxiliary Eisenstein prime and an
exponent adapted to all finite fields of the prescribed bounded degrees. -/
namespace LocalParameters

theorem choose (S : Finset Nat.Primes) (D : ℕ) :
    ∃ M l n : ℕ, 0 < M ∧ l.Prime ∧ ¬ l ∣ M ∧ 2 ≤ n ∧
      ∀ p ∈ S, p.val ∣ M ∧ ∀ i : ℕ, 1 ≤ i → i ≤ D → p.val^i - 1 ∣ n - 1 := by
  let M := ∏ p ∈ S, p.val
  have hM : 0 < M := Finset.prod_pos fun p _ => p.property.pos
  obtain ⟨l,hl,hd⟩ := Nat.exists_prime_and_dvd (show M + 1 ≠ 1 by omega)
  have hnd : ¬ l ∣ M := by
    intro h
    exact hl.one_lt.not_ge (Nat.le_of_dvd one_pos ((Nat.dvd_add_right h).mp hd))
  let f := fun p : Nat.Primes => ∏ i ∈ Finset.Icc 1 D, (p.val^i - 1)
  have hf (p : Nat.Primes) : 0 < f p := by
    apply Finset.prod_pos
    intro i hi
    have hi' := (Finset.mem_Icc.mp hi).1
    exact Nat.sub_pos_of_lt (one_lt_pow₀ p.property.one_lt (by omega))
  have hu : 0 < ∏ p ∈ S, f p := Finset.prod_pos fun p _ => hf p
  refine ⟨M,l,(∏ p ∈ S, f p)+1,hM,hl,hnd,by omega,?_⟩
  intro p hp
  refine ⟨Finset.dvd_prod_of_mem (fun q : Nat.Primes => q.val) hp,?_⟩
  intro i hi hD
  rw [Nat.add_sub_cancel]
  exact dvd_trans (Finset.dvd_prod_of_mem (fun j => p.val^j - 1)
    (Finset.mem_Icc.mpr ⟨hi,hD⟩)) (Finset.dvd_prod_of_mem f hp)

#print axioms LocalParameters.choose
end LocalParameters

