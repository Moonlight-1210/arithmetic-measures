import LocalClusters
import LocalPadic
import LocalEnergy
import Mathlib.Algebra.Order.Chebyshev

/-! Simultaneous cluster estimates for the finite places and packing
bounds for disjoint covers of conjugates in the projective line. -/
noncomputable section
open Real LocalPadic LocalChord TraceNormalize TraceRoots
open scoped Classical
namespace LocalPacking

variable {R : P} {S : Finset Nat.Primes}

theorem card (hR : Factor R) (p : Nat.Primes) :
    (R.aroots (K p)).toFinset.card = R.natDegree := by
  rw [← LocalDiscr.card (K p) hR]
  simp only [Polynomial.aroots_def]
  congr 4
  exact Subsingleton.elim _ _

theorem simultaneous (hR : Factor R) {a : Nat.Primes → ℝ}
    (h : ∀ p ∈ S, a p ≤ LocalEnergy.cost (R.aroots (K p)).toFinset) :
    ∑ p ∈ S, a p ≤ log |(R.discr : ℝ)| := by
  refine le_trans (Finset.sum_le_sum ?_) (LocalPadic.sum_bound S R.discr (ChebOrbit.discr_ne hR))
  intro p hp
  refine (h p hp).trans_eq ?_
  rw [← LocalEnergy.exact_cost (K p) hR]
  simp only [Polynomial.aroots_def]
  congr 4
  exact Subsingleton.elim _ _

section Single
variable {ι : Nat.Primes → Type*} {I : (p : Nat.Primes) → Finset (ι p)}
  {T : (p : Nat.Primes) → ι p → Finset (K p)}

theorem trees {a : (p : Nat.Primes) → ι p → ℝ} (hR : Factor R)
    (hsub : ∀ p ∈ S, ∀ i ∈ I p, T p i ⊆ (R.aroots (K p)).toFinset)
    (hlam : ∀ p ∈ S, ∀ i ∈ I p, ∀ j ∈ I p,
      ¬ Disjoint (T p i) (T p j) → T p i ⊆ T p j ∨ T p j ⊆ T p i)
    (hdiam : ∀ p ∈ S, ∀ i ∈ I p, ∀ z ∈ T p i, ∀ w ∈ T p i,
      z ≠ w → chord z (some w) ≤ exp (-(LocalClusters.depth (I p) (T p) (a p) i))) :
    ∑ p ∈ S, ∑ i ∈ I p, a p i * ((T p i).card : ℝ) * ((T p i).card - 1 : ℝ) ≤
      log |(R.discr : ℝ)| :=
  simultaneous hR fun p hp => LocalClusters.tree (hsub p hp) (hlam p hp) (hdiam p hp)

theorem occupancy {α β : Type*} {J : Finset β} {U : β → Finset α} {k m : ℕ}
    {r : ℝ} (hr : 0 ≤ r) (hk : ∑ i ∈ J, (U i).card = k) (hm : J.card ≤ m) :
    r * ((k : ℝ)^2 / m - k) ≤
      ∑ i ∈ J, r * ((U i).card : ℝ) * ((U i).card - 1 : ℝ) := by
  let f : β → ℝ := fun i => (U i).card
  have hk' : (∑ i ∈ J, f i) = (k : ℝ) := by
    unfold f
    exact_mod_cast hk
  have hs : 0 ≤ ∑ i ∈ J, f i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hu : (k : ℝ)^2 / m ≤ ∑ i ∈ J, f i ^ 2 := by
    by_cases he : m = 0
    · simpa [he] using hs
    rw [div_le_iff₀ (by positivity : 0 < (m : ℝ)), mul_comm, ← hk']
    exact (sq_sum_le_card_mul_sum_sq (s := J) (f := f)).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hm) hs)
  refine (mul_le_mul_of_nonneg_left (sub_le_sub hu (le_refl (k : ℝ))) hr).trans_eq ?_
  rw [← hk', ← Finset.sum_sub_distrib, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by unfold f; ring

theorem packing {r : Nat.Primes → ℝ} {k m : Nat.Primes → ℕ} (hR : Factor R)
    (hsub : ∀ p ∈ S, ∀ i ∈ I p, T p i ⊆ (R.aroots (K p)).toFinset)
    (hdis : ∀ p ∈ S, (I p : Set (ι p)).PairwiseDisjoint (T p))
    (hdiam : ∀ p ∈ S, ∀ i ∈ I p, ∀ z ∈ T p i, ∀ w ∈ T p i,
      z ≠ w → chord z (some w) ≤ exp (-(r p)))
    (hr : ∀ p ∈ S, 0 ≤ r p)
    (hk : ∀ p ∈ S, ∑ i ∈ I p, (T p i).card = k p)
    (hm : ∀ p ∈ S, (I p).card ≤ m p) :
    ∑ p ∈ S, r p * ((k p : ℝ)^2 / m p - k p) ≤ log |(R.discr : ℝ)| := by
  apply simultaneous hR
  intro p hp
  exact (occupancy (U := T p) (hr p hp) (hk p hp) (hm p hp)).trans
    (LocalClusters.bound (r := fun _ => r p) (hsub p hp) (hdis p hp) (hdiam p hp))
end Single

theorem tier_cost {L : Type*} [NormedField L] [IsUltrametricDist L]
    {A : Finset L} {ι : ℕ → Type*} {I : (n : ℕ) → Finset (ι n)}
    {T : (n : ℕ) → ι n → Finset L} {r : ℝ} {N : ℕ}
    (hsub : ∀ n ∈ Finset.range N, ∀ i ∈ I n, T n i ⊆ A)
    (hdis : ∀ n ∈ Finset.range N, (I n : Set (ι n)).PairwiseDisjoint (T n))
    (hdiam : ∀ n ∈ Finset.range N, ∀ i ∈ I n, ∀ z ∈ T n i, ∀ w ∈ T n i,
      z ≠ w → chord z (some w) ≤ exp (-(((n : ℝ)+1)*r)))
    (hr : 0 ≤ r) :
    ∑ n ∈ Finset.range N, ∑ i ∈ I n, r * ((T n i).card : ℝ) *
      ((T n i).card - 1 : ℝ) ≤ LocalEnergy.cost A := by
  apply LocalClusters.tiers (a := fun _ _ => r) hsub
  intro z _ w _ hne
  let shared := fun n => ∃ i ∈ I n, z ∈ T n i ∧ w ∈ T n i
  have he (n : ℕ) (hn : n ∈ Finset.range N) :
      LocalClusters.common (I n) (T n) (fun _ => r) z w = if shared n then r else 0 := by
    unfold LocalClusters.common
    by_cases h : shared n
    · rw [if_pos h]
      obtain ⟨i,hi,hz,hw⟩ := h
      rw [Finset.sum_eq_single_of_mem i hi, if_pos ⟨hz,hw⟩]
      intro j hj hji
      exact if_neg fun hh =>
        hji ((hdis n hn).elim hj hi fun hd => Finset.disjoint_left.mp hd hh.1 hz)
    rw [if_neg h]
    exact Finset.sum_eq_zero fun i hi => if_neg fun hh => h ⟨i,hi,hh⟩
  let J := (Finset.range N).filter shared
  rw [Finset.sum_congr rfl he, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  by_cases h : J.Nonempty
  · let n := J.max' h
    have hn : n ∈ J := J.max'_mem h
    obtain ⟨hn',i,hi,hz,hw⟩ := Finset.mem_filter.mp hn
    have hc : J.card ≤ n + 1 := by
      have hs : J ⊆ Finset.range (n+1) := fun j hj =>
        Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_max' J j hj))
      simpa using Finset.card_le_card hs
    exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hc :
      (J.card : ℝ) ≤ (n : ℝ)+1) hr).trans (LocalClusters.depth_le hne
      (hdiam n hn' i hi z hz w hw hne))
  change (J.card : ℝ) * r ≤ _
  rw [Finset.not_nonempty_iff_eq_empty.mp h, Finset.card_empty, Nat.cast_zero, zero_mul]
  exact kernel_nonneg z w

/-- Minimum ordered collision count for k points assigned to at most m cells,
with value zero at m = 0. When m > 0 the balanced occupancies floor(k/m)
and floor(k/m) + 1 attain this value. -/
def collisions (k m : ℕ) : ℝ :=
  let a := ((k / m : ℕ) : ℝ)
  2 * a * k - a * (a + 1) * m

theorem collisions_ge (k m : ℕ) : (k : ℝ)^2 / m - k ≤ collisions k m := by
  by_cases hm : m = 0
  · simp [hm, collisions]
  let a := k / m
  have hlo : (a : ℝ) * m ≤ k := by exact_mod_cast Nat.div_mul_le_self k m
  have hhi : (k : ℝ) ≤ ((a : ℝ) + 1) * m := by
    have ht := Nat.mod_lt k (Nat.pos_of_ne_zero hm)
    have hu : k ≤ (a + 1) * m := by
      rw [add_mul, one_mul]
      have := Nat.div_add_mod k m
      unfold a
      rw [Nat.mul_comm m] at this
      omega
    exact_mod_cast hu
  change _ ≤ 2 * (a : ℝ) * k - a * ((a : ℝ) + 1) * m
  rw [sub_le_iff_le_add, div_le_iff₀ (by positivity : 0 < (m : ℝ))]
  nlinarith [mul_nonneg (sub_nonneg.mpr hlo) (sub_nonneg.mpr hhi)]

theorem collisions_nonneg (k m : ℕ) : 0 ≤ collisions k m := by
  by_cases h : k < m
  · simp [collisions, Nat.div_eq_of_lt h]
  by_cases hm : m = 0
  · simp [hm, collisions]
  apply le_trans _ (collisions_ge k m)
  rw [sub_nonneg, le_div_iff₀ (by positivity : 0 < (m : ℝ)), sq]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast le_of_not_gt h) (by positivity)

theorem sharp_occupancy {α β : Type*} {J : Finset β} {U : β → Finset α} {k m : ℕ}
    {r : ℝ} (hr : 0 ≤ r) (hk : ∑ i ∈ J, (U i).card = k) (hm : J.card ≤ m) :
    r * collisions k m ≤
      ∑ i ∈ J, r * ((U i).card : ℝ) * ((U i).card - 1 : ℝ) := by
  let a := k / m
  let c : β → ℝ := fun i => (U i).card
  have hsum : (∑ i ∈ J, c i) = (k : ℝ) := by unfold c; exact_mod_cast hk
  have hlin (i : β) : 2 * (a : ℝ) * c i - a * ((a : ℝ) + 1) ≤ c i * (c i - 1) := by
    rcases le_or_gt (U i).card a with h|h
    · have ha : c i ≤ (a : ℝ) := by unfold c; exact_mod_cast h
      nlinarith [sq_nonneg (c i - a)]
    have ha : (a : ℝ) + 1 ≤ c i := by unfold c; exact_mod_cast h
    nlinarith [mul_nonneg (sub_nonneg.mpr ha)
      (show 0 ≤ c i - a by linarith)]
  have hu := Finset.sum_le_sum (s := J) fun i _ => hlin i
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hsum, Finset.sum_const, nsmul_eq_mul] at hu
  have hd : collisions k m ≤ ∑ i ∈ J, c i * (c i - 1) := by
    refine le_trans ?_ hu
    change 2 * (a : ℝ) * k - a * ((a : ℝ) + 1) * m ≤ _
    rw [mul_comm (↑J.card : ℝ)]
    exact sub_le_sub (le_refl _) (mul_le_mul_of_nonneg_left
      (by exact_mod_cast hm) (by positivity))
  refine (mul_le_mul_of_nonneg_left hd hr).trans_eq ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => (mul_assoc _ _ _).symm

section Layers
variable {ι : Nat.Primes → ℕ → Type*} {I : (p : Nat.Primes) → (n : ℕ) → Finset (ι p n)}
  {T : (p : Nat.Primes) → (n : ℕ) → ι p n → Finset (K p)}
  {N k : Nat.Primes → ℕ} {m : Nat.Primes → ℕ → ℕ} {r : Nat.Primes → ℝ}

theorem layers (hR : Factor R)
    (hsub : ∀ p ∈ S, ∀ n ∈ Finset.range (N p), ∀ i ∈ I p n,
      T p n i ⊆ (R.aroots (K p)).toFinset)
    (hdis : ∀ p ∈ S, ∀ n ∈ Finset.range (N p), (I p n : Set (ι p n)).PairwiseDisjoint (T p n))
    (hdiam : ∀ p ∈ S, ∀ n ∈ Finset.range (N p), ∀ i ∈ I p n, ∀ z ∈ T p n i,
      ∀ w ∈ T p n i, z ≠ w → chord z (some w) ≤ exp (-(((n : ℝ)+1)*r p)))
    (hr : ∀ p ∈ S, 0 ≤ r p)
    (hk : ∀ p ∈ S, ∀ n ∈ Finset.range (N p), ∑ i ∈ I p n, (T p n i).card = k p)
    (hm : ∀ p ∈ S, ∀ n ∈ Finset.range (N p), (I p n).card ≤ m p n) :
    ∑ p ∈ S, ∑ n ∈ Finset.range (N p), r p * ((k p : ℝ)^2 / m p n - k p) ≤
      log |(R.discr : ℝ)| := by
  apply simultaneous hR
  intro p hp
  refine le_trans (Finset.sum_le_sum ?_)
    (tier_cost (hsub p hp) (hdis p hp) (hdiam p hp) (hr p hp))
  intro n hn
  exact occupancy (U := T p n) (hr p hp) (hk p hp n hn) (hm p hp n hn)
theorem sharp_layers (hR : Factor R)
    (hsub : ∀ p ∈ S, ∀ n ∈ Finset.range (N p), ∀ i ∈ I p n,
      T p n i ⊆ (R.aroots (K p)).toFinset)
    (hdis : ∀ p ∈ S, ∀ n ∈ Finset.range (N p), (I p n : Set (ι p n)).PairwiseDisjoint (T p n))
    (hdiam : ∀ p ∈ S, ∀ n ∈ Finset.range (N p), ∀ i ∈ I p n, ∀ z ∈ T p n i,
      ∀ w ∈ T p n i, z ≠ w → chord z (some w) ≤ exp (-(((n : ℝ)+1)*r p)))
    (hr : ∀ p ∈ S, 0 ≤ r p)
    (hk : ∀ p ∈ S, ∀ n ∈ Finset.range (N p), ∑ i ∈ I p n, (T p n i).card = k p)
    (hm : ∀ p ∈ S, ∀ n ∈ Finset.range (N p), (I p n).card ≤ m p n) :
    ∑ p ∈ S, ∑ n ∈ Finset.range (N p), r p * collisions (k p) (m p n) ≤
      log |(R.discr : ℝ)| := by
  apply simultaneous hR
  intro p hp
  refine le_trans (Finset.sum_le_sum ?_)
    (tier_cost (hsub p hp) (hdis p hp) (hdiam p hp) (hr p hp))
  intro n hn
  exact sharp_occupancy (U := T p n) (hr p hp) (hk p hp n hn) (hm p hp n hn)
end Layers

#print axioms card
#print axioms tier_cost
#print axioms layers
#print axioms collisions_ge
#print axioms collisions_nonneg
#print axioms sharp_layers
#print axioms trees
#print axioms packing
end LocalPacking
