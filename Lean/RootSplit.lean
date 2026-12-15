import DualLimits
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Analysis.Normed.Group.Tannery

/-!
A literal sublist decomposition for the dual configurations of AnalyticFaces.
Every positive limiting coefficient is eventually kept. The cutoff refers to
the chosen subsequence's limit but never changes a retained coefficient.
There is no further extraction of a subsequence.
-/

noncomputable section
open MeasureTheory Filter Finset
open scoped Topology Classical

namespace RootSplit

variable {ι : Type*}

/-- d is the mass of a root block. H is its complexity d + h. -/
structure Budget (a : ℕ → ι → ℝ) (β d H : ι → ℝ) (C : ℝ) : Prop where
  nonneg : ∀ n i, 0 ≤ a n i
  mass : ∀ i, 1 ≤ d i
  cost : ∀ i, d i ≤ H i
  finite : ∀ L : ℝ, {i | H i ≤ L}.Finite
  bound : ∀ n (s : Finset ι), ∑ i ∈ s, a n i * H i ≤ C
  point : ∀ i, Tendsto (fun n => a n i) atTop (𝓝 (β i))

def keep (a : ℕ → ι → ℝ) (β : ι → ℝ) (n : ℕ) (i : ι) : ℝ :=
  if a n i ≤ 2 * β i then a n i else 0

def rest (a : ℕ → ι → ℝ) (β : ι → ℝ) (n : ℕ) (i : ι) : ℝ :=
  if a n i ≤ 2 * β i then 0 else a n i

def peak (a : ℕ → ι → ℝ) (β : ι → ℝ) (n : ℕ) : ℝ :=
  ⨆ i, rest a β n i

variable {a : ℕ → ι → ℝ} {β d H : ι → ℝ} {C : ℝ}

theorem partition (a : ℕ → ι → ℝ) (β : ι → ℝ) (n : ℕ) (i : ι) :
    keep a β n i + rest a β n i = a n i ∧
    (keep a β n i = 0 ∨ rest a β n i = 0) := by
  unfold keep rest
  split <;> simp

namespace Budget

variable (B : Budget a β d H C)
include B

theorem beta_nonneg (i : ι) : 0 ≤ β i :=
  ge_of_tendsto (B.point i) (Eventually.of_forall fun n => B.nonneg n i)

theorem d_nonneg (i : ι) : 0 ≤ d i := zero_le_one.trans (B.mass i)

theorem limits_summable : Summable (fun i => β i * d i) := by
  refine summable_of_sum_le (c:=C)
    (fun i => mul_nonneg (B.beta_nonneg i) (B.d_nonneg i)) ?_
  intro s
  have hl := tendsto_finsetSum (f:=fun i n => a n i * d i) s
    (fun i _ => (B.point i).mul_const (d i))
  apply le_of_tendsto hl
  exact Eventually.of_forall fun n =>
    (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (B.cost i) (B.nonneg n i)).trans
      (B.bound n s)

theorem row_summable (n : ℕ) : Summable (fun i => a n i * d i) := by
  refine summable_of_sum_le (c:=C)
    (fun i => mul_nonneg (B.nonneg n i) (B.d_nonneg i)) ?_
  intro s
  exact (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (B.cost i) (B.nonneg n i)).trans
    (B.bound n s)

theorem keep_nonneg (n : ℕ) (i : ι) : 0 ≤ keep a β n i := by
  unfold keep
  split
  · exact B.nonneg n i
  · exact le_rfl

theorem rest_nonneg (n : ℕ) (i : ι) : 0 ≤ rest a β n i := by
  unfold rest
  split
  · exact le_rfl
  · exact B.nonneg n i

theorem keep_limit (i : ι) :
    Tendsto (fun n => keep a β n i) atTop (𝓝 (β i)) := by
  rcases (B.beta_nonneg i).eq_or_lt with hz | hp
  · have hall : ∀ n, keep a β n i = β i := by
      intro n
      unfold keep
      split <;> linarith [B.nonneg n i]
    simp only [hall]
    exact tendsto_const_nhds
  · apply (B.point i).congr'
    filter_upwards [(B.point i).eventually (gt_mem_nhds (by linarith : β i < 2 * β i))]
      with n hn
    exact (if_pos (le_of_lt hn)).symm

theorem rest_limit (i : ι) :
    Tendsto (fun n => rest a β n i) atTop (𝓝 0) := by
  have ht := (B.point i).sub (B.keep_limit i)
  rw [sub_self] at ht
  exact ht.congr' (Eventually.of_forall fun n => by
    change a n i - keep a β n i = rest a β n i
    linarith [(partition a β n i).1])

/-- Weighted variation of all atoms at once. The distance between the two
root measures on every measurable set is bounded by this quantity. -/
theorem atomic_variation :
    Tendsto (fun n => ∑' i, |keep a β n i - β i| * d i) atTop (𝓝 0) := by
  have hl : Tendsto (fun n => ∑' i, |keep a β n i - β i| * d i)
      atTop (𝓝 (∑' _i : ι, (0:ℝ))) := by
    apply tendsto_tsum_of_dominated_convergence B.limits_summable
    · intro i
      simpa using ((B.keep_limit i).sub_const (β i)).abs.mul_const (d i)
    · apply Eventually.of_forall
      intro n i
      rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (abs_nonneg _) (B.d_nonneg i))]
      refine mul_le_mul_of_nonneg_right ?_ (B.d_nonneg i)
      apply abs_le.mpr
      unfold keep
      split <;> constructor <;> linarith [B.nonneg n i,B.beta_nonneg i]
  simpa using hl

theorem term_bound (n : ℕ) (i : ι) : a n i * H i ≤ C := by
  simpa using B.bound n {i}

theorem rest_le_peak (n : ℕ) (i : ι) : rest a β n i ≤ peak a β n := by
  have hb : BddAbove (Set.range (rest a β n)) := by
    refine ⟨C, ?_⟩
    rintro _ ⟨j,rfl⟩
    have h := mul_le_mul_of_nonneg_left ((B.mass j).trans (B.cost j)) (B.nonneg n j)
    linarith [B.term_bound n j,(partition a β n j).1,B.keep_nonneg n j]
  exact le_ciSup hb i

theorem peak_nonneg (n : ℕ) : 0 ≤ peak a β n := Real.iSup_nonneg (B.rest_nonneg n)

/-- Complexity properness upgrades pointwise convergence of the remainder
to uniform convergence over the entire index type, even for an empty list. -/
theorem peak_limit : Tendsto (peak a β) atTop (𝓝 0) := by
  refine tendsto_order.mpr ⟨fun b hb => Eventually.of_forall fun n =>
    hb.trans_le (B.peak_nonneg n), ?_⟩
  intro ε hε
  have he : 0 < ε/2 := half_pos hε
  have ht : ∀ᶠ n in atTop, ∀ i ∈ {i | H i ≤ C/(ε/2)}, rest a β n i < ε/2 :=
    (B.finite _).eventually_all.mpr fun i _ => (B.rest_limit i).eventually (gt_mem_nhds he)
  filter_upwards [ht] with n hn
  apply lt_of_le_of_lt _ (half_lt_self hε)
  apply Real.iSup_le _ he.le
  intro i
  by_cases hi : H i ≤ C/(ε/2)
  · exact (hn i hi).le
  · have hcost : 0 ≤ H i := (B.d_nonneg i).trans (B.cost i)
    have hgt : C < ε/2 * H i := by
      rw [mul_comm]
      exact (div_lt_iff₀ he).mp (lt_of_not_ge hi)
    by_contra! hbad
    have ha : ε/2 ≤ a n i := by linarith [(partition a β n i).1,B.keep_nonneg n i]
    exact hgt.not_ge ((mul_le_mul_of_nonneg_right ha hcost).trans (B.term_bound n i))

end Budget

#print axioms Budget.limits_summable
#print axioms Budget.atomic_variation
#print axioms Budget.peak_limit
end RootSplit

