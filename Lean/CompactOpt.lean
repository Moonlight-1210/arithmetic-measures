import CompactDual

/-! Strong dual alternative with an arbitrary family of continuous tests.
The dual variables are finite lists of strictly positive weights. -/
noncomputable section
open MeasureTheory Real Set
open scoped Classical
namespace CompactDual
variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [Nonempty X]
variable {ι : Type*}

def NoGap (f : ι → C(X,ℝ)) (F : C(X,ℝ)) : Prop :=
  ∀ (J : Finset ι) (w : ι → ℝ), (∀ i ∈ J, 0 < w i) →
    ∃ x : X, 0 ≤ F x + ∑ i ∈ J, w i * f i x

variable {f : ι → C(X,ℝ)} {F : C(X,ℝ)}
omit [CompactSpace X] [Nonempty X] in
lemma weighted (h : NoGap f F) (J : Finset ι) (w : J → ℝ) (hw : ∀ i, 0 ≤ w i)
    {c : ℝ} (hc : 0 < c) :
    ∃ x, 0 ≤ c*F x + ∑ i : J, w i * f i x := by
  let g : ι → ℝ := fun i => if hi : i ∈ J then w ⟨i,hi⟩/c else 0
  let S := J.filter fun i => 0 < g i
  obtain ⟨x,hx⟩ := h S g (fun i hi => (Finset.mem_filter.mp hi).2)
  refine ⟨x,?_⟩
  have he : (∑ i ∈ S, g i * f i x) = ∑ i ∈ J, g i * f i x := by
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro i hi hs
    have h0 : 0 ≤ g i := by simpa [g,hi] using div_nonneg (hw ⟨i,hi⟩) hc.le
    have h1 : ¬ 0 < g i := fun hh => hs (Finset.mem_filter.mpr ⟨hi,hh⟩)
    rw [le_antisymm (le_of_not_gt h1) h0,zero_mul]
  rw [he,← Finset.sum_attach J] at hx
  have hm := mul_nonneg hc.le hx
  rw [mul_add,Finset.mul_sum] at hm
  refine hm.trans (le_of_eq (congrArg (c * F x + ·) ?_))
  change (∑ i : J, c * (g i * f i x)) = _
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← mul_assoc]
  simp [g,i.property]
  left
  field_simp

lemma weighted_nn (h : NoGap f F) (J : Finset ι) (w : J → ℝ) (hw : ∀ i, 0 ≤ w i)
    {c : ℝ} (hc : 0 ≤ c) :
    ∃ x, 0 ≤ c*F x + ∑ i : J, w i * f i x := by
  rcases hc.eq_or_lt with h0|hp
  · subst c
    let G := fun x => ∑ i : J, w i * f i x
    have hg : Continuous G := by unfold G; fun_prop
    obtain ⟨x,_,hx⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hg.continuousOn
    obtain ⟨y,_,hy⟩ := isCompact_univ.exists_isMaxOn univ_nonempty F.continuous.continuousOn
    refine ⟨x,?_⟩
    rw [zero_mul,zero_add]
    change 0 ≤ G x
    by_contra! hneg
    obtain ⟨d,hd,hd'⟩ := exists_pos_mul_lt (neg_pos.mpr hneg) (F y)
    obtain ⟨z,hz⟩ := weighted h J w hw hd
    have h1 : G z ≤ G x := hx (mem_univ z)
    have h2 : F z ≤ F y := hy (mem_univ z)
    change 0 ≤ d * F z + G z at hz
    linarith [mul_le_mul_of_nonneg_left h2 hd.le]
  exact weighted h J w hw hp

variable [T2Space X] [MeasurableSpace X] [BorelSpace X]

theorem simultaneous (h : NoGap f F) :
    ∃ μ : ProbabilityMeasure X, 0 ≤ expect F μ ∧ ∀ i, 0 ≤ expect (f i) μ := by
  let S := fun i => {μ : ProbabilityMeasure X | 0 ≤ expect (f i) μ}
  have hc (i : ι) : IsClosed (S i) := isClosed_le continuous_const (cont _)
  have ht : IsCompact {μ : ProbabilityMeasure X | 0 ≤ expect F μ} :=
    (isClosed_le continuous_const (cont F)).isCompact
  have hs (s : Finset ι) :
      ({μ : ProbabilityMeasure X | 0 ≤ expect F μ} ∩ ⋂ i ∈ s, S i).Nonempty := by
    let u : Option s → C(X,ℝ) := fun i => Option.elim i F (fun j => f j)
    have hu (w : Option s → ℝ) (hw : ∀ i, 0 ≤ w i) :
        ∃ x, 0 ≤ ∑ i, w i * u i x := by
      obtain ⟨x,hx⟩ := weighted_nn h s (fun j => w (some j))
        (fun i => hw (some i)) (hw none)
      refine ⟨x,?_⟩
      rw [Fintype.sum_option]
      exact hx
    obtain ⟨μ,hμ⟩ := feasible u hu
    refine ⟨μ,hμ none,mem_iInter.mpr fun i => mem_iInter.mpr fun hi => ?_⟩
    exact hμ (some ⟨i,hi⟩)
  obtain ⟨μ,h0,hμ⟩ := ht.inter_iInter_nonempty S hc hs
  exact ⟨μ,h0,mem_iInter.mp hμ⟩

#print axioms weighted_nn
#print axioms simultaneous
end CompactDual
