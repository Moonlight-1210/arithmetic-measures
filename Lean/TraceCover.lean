import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
A quantitative obstruction for primitives of rational functions. A fixed
probability with bounded negative potential cannot give a rational primitive
arbitrarily small L¹ norm at a fixed degree and fixed log derivative budget.
-/
noncomputable section
open MeasureTheory Real Filter Polynomial Metric
open scoped Classical
namespace TraceCover

variable {p q : ℝ[X]} {f : ℝ → ℝ} {c x y s K : ℝ} {D : ℕ}

def cuts (p q : ℝ[X]) (c : ℝ) : Finset ℝ :=
  q.roots.toFinset ∪ (p-C c*q).roots.toFinset ∪ (p-C (-c)*q).roots.toFinset

def segment (S : Finset ℝ) (x : ℝ) := (S.filter (· < x)).card

def ratio (p q : ℝ[X]) (x : ℝ) := p.eval x / q.eval x

def good (p q : ℝ[X]) (f : ℝ → ℝ) (c : ℝ) (x : ℝ) : Prop :=
  x ∉ cuts p q c ∧ |f x| ≤ c^2 ∧ c < |ratio p q x|

lemma cuts_card (hp : p.natDegree ≤ D) (hq : q.natDegree ≤ D) :
    (cuts p q c).card ≤ 3*D := by
  have h₁ := q.roots.toFinset_card_le.trans ((card_roots' q).trans hq)
  have h₂ (a : ℝ) : (p-C a*q).roots.toFinset.card ≤ D :=
    (Multiset.toFinset_card_le _).trans ((card_roots' _).trans
      ((natDegree_sub_le _ _).trans (max_le hp ((natDegree_C_mul_le _ _).trans hq))))
  unfold cuts
  refine (Finset.card_union_le _ _).trans ?_
  exact (Nat.add_le_add ((Finset.card_union_le _ _).trans (Nat.add_le_add h₁ (h₂ c)))
    (h₂ (-c))).trans (by omega)

lemma same_segment {S : Finset ℝ} (h : segment S x = segment S y) (hy : y ∉ S)
    {t : ℝ} (ht : t ∈ Set.Icc x y) : t ∉ S := by
  intro hi
  have hsub : S.filter (· < x) ⊆ S.filter (· < y) := by
    intro u hu
    obtain ⟨hu',hu''⟩ := Finset.mem_filter.mp hu
    exact Finset.mem_filter.mpr ⟨hu',hu''.trans_le (ht.1.trans ht.2)⟩
  have he := Finset.eq_of_subset_of_card_le hsub (le_of_eq h.symm)
  have ht' : t ∈ S.filter (· < y) := Finset.mem_filter.mpr ⟨hi,
    lt_of_le_of_ne ht.2 (fun e => hy (e ▸ hi))⟩
  rw [← he] at ht'
  exact ht.1.not_gt (Finset.mem_filter.mp ht').2

lemma root_cut (hq : q ≠ 0) (hx : x ∉ cuts p q c) : q.eval x ≠ 0 := by
  intro he
  have hu : x ∈ q.roots := (mem_roots hq).mpr he
  exact hx (by simp [cuts,hu])

lemma level_root {a : ℝ} (hx : q.eval x ≠ 0) (hy : q.eval y ≠ 0)
    (h : ratio p q x ≠ a) (e : ratio p q y = a) :
    y ∈ (p-C a*q).roots.toFinset := by
  have hn : p-C a*q ≠ 0 := by
    intro he
    apply h
    apply (div_eq_iff hx).mpr
    rw [sub_eq_zero.mp he,eval_mul,eval_C]
  rw [Multiset.mem_toFinset,mem_roots hn]
  change (p-C a*q).eval y = 0
  rw [eval_sub,eval_mul,eval_C,sub_eq_zero]
  exact (div_eq_iff hy).mp e

lemma high_on_segment (hq : q ≠ 0) (hc : 0 < c) (hx : good p q f c x)
    (hy : good p q f c y) (hi : segment (cuts p q c) x = segment (cuts p q c) y)
    {t : ℝ} (ht : t ∈ Set.Icc x y) : c ≤ |ratio p q t| := by
  by_contra! hl
  have hreg (u : ℝ) (hu : u ∈ Set.Icc x t) : u ∉ cuts p q c :=
    same_segment hi hy.1 ⟨hu.1,hu.2.trans ht.2⟩
  have hc' : ContinuousOn (fun u => |ratio p q u|) (Set.Icc x t) :=
    (p.continuous.continuousOn.div q.continuous.continuousOn
      (fun u hu => root_cut hq (hreg u hu))).abs
  obtain ⟨u,hu,he⟩ := intermediate_value_Icc' ht.1 hc' (show c ∈
    Set.Icc |ratio p q t| |ratio p q x| from ⟨hl.le,hx.2.2.le⟩)
  have hq₁ := root_cut hq hx.1
  have hq₂ := root_cut hq (hreg u hu)
  have hh : ¬ (ratio p q x = c ∨ ratio p q x = -c) :=
    fun h => hx.2.2.ne ((abs_eq hc.le).mpr h).symm
  apply hreg u hu
  rcases (abs_eq hc.le).mp he with e|e
  · exact Finset.mem_union_left _ (Finset.mem_union_right _
      (level_root hq₁ hq₂ (fun h => hh (Or.inl h)) e))
  exact Finset.mem_union_right _ (level_root hq₁ hq₂ (fun h => hh (Or.inr h)) e)

lemma diameter' (hq : q ≠ 0) (hc : 0 < c)
    (hf : ∀ u : ℝ, q.eval u ≠ 0 → HasDerivAt f (ratio p q u) u)
    (hx : good p q f c x) (hy : good p q f c y)
    (hi : segment (cuts p q c) x = segment (cuts p q c) y) (hxy : x < y) :
    y-x ≤ 2*c := by
  have hder (t : ℝ) (ht : t ∈ Set.Icc x y) :=
    hf t (root_cut hq (same_segment hi hy.1 ht))
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope f (ratio p q) hxy
    (fun u hu => (hder u hu).continuousAt.continuousWithinAt)
    (fun u hu => hder u (Set.Ioo_subset_Icc_self hu))
  have hv := high_on_segment hq hc hx hy hi (Set.Ioo_subset_Icc_self ht)
  rw [he,abs_div,abs_of_pos (sub_pos.mpr hxy),le_div_iff₀ (sub_pos.mpr hxy)] at hv
  apply le_of_mul_le_mul_left _ hc
  linarith [abs_sub (f y) (f x),hx.2.1,hy.2.1]

lemma diameter (hq : q ≠ 0) (hc : 0 < c)
    (hf : ∀ u : ℝ, q.eval u ≠ 0 → HasDerivAt f (ratio p q u) u)
    (hx : good p q f c x) (hy : good p q f c y)
    (hi : segment (cuts p q c) x = segment (cuts p q c) y) : dist x y ≤ 2*c := by
  rw [Real.dist_eq]
  rcases lt_trichotomy x y with h|h|h
  · rw [abs_sub_comm,abs_of_pos (sub_pos.mpr h)]
    exact diameter' hq hc hf hx hy hi h
  · rw [h,sub_self,abs_zero]; positivity
  rw [abs_of_pos (sub_pos.mpr h)]
  exact diameter' hq hc hf hy hx hi.symm h

/-- At most 3D+1 closed balls suffice, without any assumptions on the
location or reality of the roots of the numerator and denominator. -/
theorem cover (hp : p.natDegree ≤ D) (hd : q.natDegree ≤ D)
    (hq : q ≠ 0) (hc : 0 < c)
    (hf : ∀ u : ℝ, q.eval u ≠ 0 → HasDerivAt f (ratio p q u) u) :
    ∃ z : ℕ → ℝ, ∀ x : ℝ, good p q f c x →
      x ∈ ⋃ i ∈ Finset.range (3*D+1), closedBall (z i) (2*c) := by
  let j := segment (cuts p q c)
  have hu (i : ℕ) : ∃ z : ℝ, ∀ x : ℝ, good p q f c x → j x = i → dist x z ≤ 2*c := by
    by_cases h : ∃ x : ℝ, good p q f c x ∧ j x = i
    · obtain ⟨z,hz,hzi⟩ := h
      exact ⟨z,fun _ hx hi => diameter hq hc hf hx hz (hi.trans hzi.symm)⟩
    exact ⟨0,fun x hx hi => (h ⟨x,hx,hi⟩).elim⟩
  choose z hz using hu
  refine ⟨z,fun x hx => ?_⟩
  have hi : j x ≤ 3*D := (Finset.card_filter_le _ _).trans (cuts_card hp hd)
  apply Set.mem_iUnion₂.mpr
  exact ⟨j x,Finset.mem_range.mpr (Nat.lt_succ_of_le hi),mem_closedBall.mpr (hz _ x hx rfl)⟩

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] [NullSingletonClass μ]

def loss (x : ℝ) := max 0 (-log |x|)

def BoundedPotential (μ : Measure ℝ) (K : ℝ) : Prop :=
  ∀ z : ℝ, Integrable (fun x : ℝ => loss (x-z)) μ ∧
    (∫ x : ℝ, loss (x-z) ∂μ) ≤ K

def scale (s : ℝ) := exp (-(s/4))

lemma scale_pos (s : ℝ) : 0 < scale s := exp_pos _

lemma small_ball (hpot : BoundedPotential μ K) (hs : 8 ≤ s) (z : ℝ) :
    s * μ.real (closedBall z (2*scale s)) ≤ 8*K := by
  let S := closedBall z (2*scale s)
  have hS : MeasurableSet S := isClosed_closedBall.measurableSet
  have hne : ∀ᵐ x : ℝ ∂μ, x ≠ z := by
    rw [ae_iff]
    simp
  have hi : S.indicator (fun _ : ℝ => s/8) ≤ᵐ[μ] (fun x => loss (x-z)) := by
    filter_upwards [hne] with x hx
    by_cases hm : x ∈ S
    · rw [Set.indicator_of_mem hm]
      have hh : |x-z| ≤ 2*scale s := by simpa [S,mem_closedBall,Real.dist_eq] using hm
      have hh' := Real.log_le_log (abs_pos.mpr (sub_ne_zero.mpr hx)) hh
      rw [Real.log_mul two_ne_zero (scale_pos s).ne',scale,Real.log_exp] at hh'
      exact le_trans (by linarith [Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)]
        : s/8 ≤ -log |x-z|) (le_max_right _ _)
    rw [Set.indicator_of_notMem hm]
    exact le_max_left _ _
  have hu := (integral_mono_ae ((integrable_const _).indicator hS) (hpot z).1 hi).trans
    (hpot z).2
  rw [integral_indicator hS,setIntegral_const,smul_eq_mul] at hu
  change s * μ.real S ≤ _
  linarith

lemma good_mass (hp : p.natDegree ≤ D) (hd : q.natDegree ≤ D)
    (hq : q ≠ 0) (hs : 8 ≤ s) (hpot : BoundedPotential μ K)
    (hf : ∀ u : ℝ, q.eval u ≠ 0 → HasDerivAt f (ratio p q u) u) :
    s * μ.real {x | good p q f (scale s) x} ≤ (3*(D:ℝ)+1)*(8*K) := by
  obtain ⟨z,hz⟩ := cover hp hd hq (scale_pos s) hf
  let L := Finset.range (3*D+1)
  let B := fun i => closedBall (z i) (2*scale s)
  have hm : μ.real {x | good p q f (scale s) x} ≤ ∑ i ∈ L, μ.real (B i) :=
    (measureReal_mono (fun {x} hx => hz x hx) (measure_ne_top μ _)).trans (measureReal_biUnion_finset_le L B)
  refine le_trans (mul_le_mul_of_nonneg_left hm (show 0 ≤ s by linarith)) ?_
  rw [Finset.mul_sum]
  have hh := Finset.sum_le_sum (s:=L) (fun i _ => small_ball hpot hs (z i))
  rw [Finset.sum_const,nsmul_eq_mul,Finset.card_range] at hh
  push_cast at hh
  exact hh

/-- The logarithmic derivative and the small L¹ norm force a degree cost.
The hypotheses correspond to (14), (17), and (18). The negative logarithm
is zero by convention at a zero of a polynomial. The root sets are therefore
removed explicitly before applying Markov's inequality. -/
theorem degree_cost (hp : p.natDegree ≤ D) (hd : q.natDegree ≤ D)
    (hn : p ≠ 0) (hq : q ≠ 0) (hs : 8 ≤ s) (hK : 0 ≤ K)
    (hpot : BoundedPotential μ K)
    (hf : ∀ u : ℝ, q.eval u ≠ 0 → HasDerivAt f (ratio p q u) u)
    (hfi : Integrable f μ) (hsmall : (∫ x : ℝ, |f x| ∂μ) ≤ (scale s)^2/4)
    (hgi : Integrable (fun x : ℝ => loss (ratio p q x)) μ)
    (hlog : (∫ x : ℝ, loss (ratio p q x) ∂μ) ≤ K*((D:ℝ)+1)) :
    s ≤ 40*K*((D:ℝ)+1) := by
  let S := {x : ℝ | (scale s)^2 ≤ |f x|}
  let T := {x : ℝ | s/4 ≤ loss (ratio p q x)}
  let U := {x : ℝ | good p q f (scale s) x}
  let V := cuts p q (scale s) ∪ p.roots.toFinset
  have hS : μ.real S ≤ 1/4 := by
    have hh := (mul_meas_ge_le_integral_of_nonneg
      (Eventually.of_forall fun x => abs_nonneg (f x)) hfi.abs ((scale s)^2)).trans hsmall
    apply le_of_mul_le_mul_left _ (pow_pos (scale_pos s) 2)
    change (scale s)^2 * μ.real S ≤ _ at hh
    linarith
  have hT : s * μ.real T ≤ 4*K*((D:ℝ)+1) := by
    have hh := (mul_meas_ge_le_integral_of_nonneg
      (Eventually.of_forall fun x => le_max_left 0 (-log |ratio p q x|)) hgi (s/4)).trans hlog
    change (s/4) * μ.real T ≤ _ at hh
    linarith
  have hU : s * μ.real U ≤ (3*(D:ℝ)+1)*(8*K) := good_mass hp hd hq hs hpot hf
  have hV : μ.real (↑V : Set ℝ) = 0 := by
    rw [measureReal_def,V.finite_toSet.measure_zero μ]
    simp
  have huniv : Set.univ ⊆ S ∪ T ∪ U ∪ (↑V : Set ℝ) := by
    intro x _
    by_cases hv : x ∈ V
    · exact Or.inr hv
    left
    have hx₀ : x ∉ cuts p q (scale s) := fun he => hv (Finset.mem_union_left _ he)
    have hp₀ : p.eval x ≠ 0 := by
      intro he
      exact hv (Finset.mem_union_right _ (Multiset.mem_toFinset.mpr ((mem_roots hn).mpr he)))
    by_cases h₁ : (scale s)^2 ≤ |f x|
    · exact Or.inl (Or.inl h₁)
    by_cases h₂ : scale s < |ratio p q x|
    · exact Or.inr ⟨hx₀,le_of_not_ge h₁,h₂⟩
    left
    right
    have hu := Real.log_le_log (abs_pos.mpr (div_ne_zero hp₀ (root_cut hq hx₀)))
      (le_of_not_gt h₂)
    rw [scale,Real.log_exp] at hu
    exact le_trans (by unfold ratio; linarith : s/4 ≤ -log |ratio p q x|) (le_max_right _ _)
  have hu := (measureReal_mono (μ:=μ) huniv).trans (measureReal_union_le _ _)
  rw [probReal_univ,hV] at hu
  have htot : 1 ≤ 1/4 + μ.real T + μ.real U := by
    linarith [measureReal_union_le (μ:=μ) (S ∪ T) U,measureReal_union_le (μ:=μ) S T]
  have ht := mul_le_mul_of_nonneg_left htot (show 0 ≤ s by linarith)
  linarith [mul_nonneg hK (Nat.cast_nonneg (α:=ℝ) D)]

#print axioms cover
#print axioms degree_cost
#print axioms small_ball
end TraceCover
end

