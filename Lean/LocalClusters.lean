import LocalChord

/-! Ordered collision counts at one or several scales of the chordal metric. -/
noncomputable section
open Real LocalChord
open scoped Classical
namespace LocalClusters

section Counting
variable {α ι : Type*} {S : Finset α} {I : Finset ι} {T : ι → Finset α}

def common (I : Finset ι) (T : ι → Finset α) (r : ι → ℝ) (z w : α) : ℝ :=
  ∑ i ∈ I, if z ∈ T i ∧ w ∈ T i then r i else 0

private lemma count_one {A : Finset α} (hA : A ⊆ S) (c : ℝ) :
    c * (A.card : ℝ) * ((A.card : ℝ) - 1) =
      ∑ z ∈ S, ∑ w ∈ S, if z = w then 0 else if z ∈ A ∧ w ∈ A then c else 0 := by
  have row (z : α) (hz : z ∈ A) :
      (∑ w ∈ S, if z = w then 0 else if z ∈ A ∧ w ∈ A then c else 0) =
      (A.card : ℝ) * c - c := by
    rw [← Finset.sum_subset hA (by intro w _ hw; simp [hw])]
    calc
      _ = ∑ w ∈ A, (c - if z = w then c else 0) := by
        refine Finset.sum_congr rfl fun w hw => ?_
        by_cases he : z = w <;> simp [he, hz, hw]
      _ = _ := by rw [Finset.sum_sub_distrib, Finset.sum_ite_eq, if_pos hz,
        Finset.sum_const, nsmul_eq_mul]
  rw [← Finset.sum_subset hA (by intro z _ hz; simp [hz]), Finset.sum_congr rfl row,
    Finset.sum_const, nsmul_eq_mul]
  ring

/-- Inclusion is not required to be strict. Even repeated or overlapping clusters are allowed. -/
theorem counting (hsub : ∀ i ∈ I, T i ⊆ S) (r : ι → ℝ) :
    ∑ i ∈ I, r i * ((T i).card : ℝ) * ((T i).card - 1 : ℝ) =
      ∑ z ∈ S, ∑ w ∈ S, if z = w then 0 else common I T r z w := by
  simp_rw [Finset.sum_congr rfl (fun i hi => count_one (hsub i hi) (r i))]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Finset.sum_ite_irrel, Finset.sum_const_zero]
  rfl
end Counting

variable {K : Type*} [NormedField K] {ι : Type*} {S : Finset K}
  {I : Finset ι} {T : ι → Finset K} {r : ι → ℝ}

theorem depth_le {z w : K} (hne : z ≠ w) {c : ℝ}
    (h : chord z (some w) ≤ exp (-c)) : c ≤ kernel z w := by
  have hn := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hm := mul_pos (LocalChord.pos z) (LocalChord.pos w)
  rw [chord] at h
  have hl := log_le_log (div_pos hn hm) h
  rw [Real.log_div hn.ne' hm.ne', Real.log_mul (LocalChord.pos z).ne'
    (LocalChord.pos w).ne', Real.log_exp] at hl
  rw [kernel, if_neg hne]
  linarith

theorem overlap (hsub : ∀ i ∈ I, T i ⊆ S)
    (hbudget : ∀ z ∈ S, ∀ w ∈ S, z ≠ w → common I T r z w ≤ kernel z w) :
    ∑ i ∈ I, r i * ((T i).card : ℝ) * ((T i).card - 1 : ℝ) ≤
      ∑ z ∈ S, ∑ w ∈ S, kernel z w := by
  rw [counting hsub]
  refine Finset.sum_le_sum fun z hz => Finset.sum_le_sum fun w hw => ?_
  by_cases h : z = w
  · simp [kernel, h]
  rw [if_neg h]
  exact hbudget z hz w hw h

/-- A budget may be charged at several levels. The index type of a cluster may
depend on the level. Disjointness inside a level is not needed. -/
theorem tiers {δ : Type*} {ι' : δ → Type*} {L : Finset δ}
    {J : (d : δ) → Finset (ι' d)} {U : (d : δ) → ι' d → Finset K}
    {a : (d : δ) → ι' d → ℝ}
    (hsub : ∀ d ∈ L, ∀ i ∈ J d, U d i ⊆ S)
    (hbudget : ∀ z ∈ S, ∀ w ∈ S, z ≠ w →
      ∑ d ∈ L, common (J d) (U d) (a d) z w ≤ kernel z w) :
    ∑ d ∈ L, ∑ i ∈ J d, a d i * ((U d i).card : ℝ) * ((U d i).card - 1 : ℝ) ≤
      ∑ z ∈ S, ∑ w ∈ S, kernel z w := by
  have h := overlap (S := S) (I := L.sigma J) (T := fun p => U p.1 p.2)
    (r := fun p => a p.1 p.2)
    (fun p hp => hsub p.1 (Finset.mem_sigma.mp hp).1 p.2 (Finset.mem_sigma.mp hp).2)
    (by
      intro z hz w hw hne
      rw [common, Finset.sum_sigma]
      exact hbudget z hz w hw hne)
  rw [Finset.sum_sigma] at h
  exact h

variable [IsUltrametricDist K]

theorem bound (hsub : ∀ i ∈ I, T i ⊆ S) (hdis : (I : Set ι).PairwiseDisjoint T)
    (hdiam : ∀ i ∈ I, ∀ z ∈ T i, ∀ w ∈ T i, z ≠ w → chord z (some w) ≤ exp (-(r i))) :
    ∑ i ∈ I, r i * ((T i).card : ℝ) * ((T i).card - 1 : ℝ) ≤
      ∑ z ∈ S, ∑ w ∈ S, kernel z w := by
  apply overlap hsub
  intro z _ w _ hne
  unfold common
  by_cases h : ∃ i ∈ I, z ∈ T i ∧ w ∈ T i
  · obtain ⟨i,hi,hz,hw⟩ := h
    rw [Finset.sum_eq_single_of_mem i hi, if_pos ⟨hz,hw⟩]
    · exact depth_le hne (hdiam i hi z hz w hw hne)
    intro j hj hji
    exact if_neg fun hh => hji (hdis.elim hj hi fun hd => Finset.disjoint_left.mp hd hh.1 hz)
  push Not at h
  rw [Finset.sum_eq_zero (fun i hi => if_neg (fun hh => h i hi hh.1 hh.2))]
  exact kernel_nonneg z w

/-- Depth of a cluster, summing increments over all its ancestors, including itself. -/
def depth {α : Type*} (I : Finset ι) (T : ι → Finset α) (r : ι → ℝ) (i : ι) :=
  ∑ j ∈ I, if T i ⊆ T j then r j else 0

/-- In a finite laminar family, local diameter certificates using cumulative
depths suffice. There is no sign restriction on increments or depth. -/
theorem tree (hsub : ∀ i ∈ I, T i ⊆ S)
    (hlam : ∀ i ∈ I, ∀ j ∈ I, ¬ Disjoint (T i) (T j) → T i ⊆ T j ∨ T j ⊆ T i)
    (hdiam : ∀ i ∈ I, ∀ z ∈ T i, ∀ w ∈ T i,
      z ≠ w → chord z (some w) ≤ exp (-(depth I T r i))) :
    ∑ i ∈ I, r i * ((T i).card : ℝ) * ((T i).card - 1 : ℝ) ≤
      ∑ z ∈ S, ∑ w ∈ S, kernel z w := by
  apply overlap hsub
  intro z _ w _ hne
  let J := I.filter fun j => z ∈ T j ∧ w ∈ T j
  by_cases h : J.Nonempty
  · obtain ⟨i,hi,hmin⟩ := Finset.exists_min_image J (fun j => (T j).card) h
    obtain ⟨hiI,hz,hw⟩ := Finset.mem_filter.mp hi
    refine le_trans (le_of_eq ?_) (depth_le hne (hdiam i hiI z hz w hw hne))
    unfold common depth
    refine Finset.sum_congr rfl fun j hj => ?_
    have he : z ∈ T j ∧ w ∈ T j ↔ T i ⊆ T j := by
      refine ⟨fun hh => ?_, fun hij => ⟨hij hz, hij hw⟩⟩
      rcases hlam i hiI j hj (fun hd => Finset.disjoint_left.mp hd hz hh.1) with hij|hji
      · exact hij
      exact (Finset.eq_of_subset_of_card_le hji (hmin j (Finset.mem_filter.mpr ⟨hj,hh⟩))).symm.subset
    simp only [he]
  unfold common
  rw [Finset.sum_eq_zero (fun i hi => if_neg
    (fun hh => h ⟨i, Finset.mem_filter.mpr ⟨hi, hh⟩⟩))]
  exact kernel_nonneg z w

#print axioms counting
#print axioms overlap
#print axioms tiers
#print axioms bound
#print axioms tree
end LocalClusters
