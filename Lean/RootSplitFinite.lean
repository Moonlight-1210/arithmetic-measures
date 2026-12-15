import RootSplitCompact

/-! Automatic local finiteness of separated configurations. The cross
inequality gives an explicit mutual distance bound depending only on
the two complexities. In particular the index type need not be countable
a priori, and no algebraicity or conjugation symmetry is needed. -/
noncomputable section
open MeasureTheory Filter Finset Real
open scoped Topology Classical

namespace RootSplit.Circle
variable {ι : Type*} {S : ι → Finset ℂ} {ell : ι → ℝ}

def complexity (S : ι → Finset ℂ) (ell : ι → ℝ) (i : ι) : ℝ :=
  (S i).card + ell i + ∑ z ∈ S i, log⁺ ‖z‖

structure Config (S : ι → Finset ℂ) (ell : ι → ℝ) : Prop where
  ne : ∀ i, (S i).Nonempty
  nn : ∀ i, 0 ≤ ell i
  disj : ∀ i j, i ≠ j → Disjoint (S i) (S j)
  block : ∀ i j, TracePoisson.integralBlock (S i) (S j) (ell i) (ell j)

namespace Config
variable (G : Config S ell)
include G

lemma degree_one (i : ι) : 1 ≤ degree (centers S) i := by
  rw [centers_degree]
  exact_mod_cast Nat.succ_le_of_lt (Finset.card_pos.mpr (G.ne i))

lemma degree_le (i : ι) : degree (centers S) i ≤ complexity S ell i := by
  rw [centers_degree,complexity]
  exact (le_add_of_nonneg_right (G.nn i)).trans
    (le_add_of_nonneg_right (sum_nonneg fun _ _ => posLog_nonneg))

omit G in
lemma ell_le (i : ι) : ell i ≤ complexity S ell i :=
  (le_add_of_nonneg_left (Nat.cast_nonneg _)).trans
    (le_add_of_nonneg_right (sum_nonneg fun _ _ => posLog_nonneg))

lemma log_le (i : ι) : (∑ z ∈ S i, log⁺ ‖z‖) ≤ complexity S ell i :=
  le_add_of_nonneg_left (add_nonneg (Nat.cast_nonneg _) (G.nn i))

lemma root_bound {i : ι} {z : ℂ} (hz : z ∈ S i) {L : ℝ}
    (hi : complexity S ell i ≤ L) : ‖z‖ ≤ exp L := by
  have hh := (single_le_sum (s:=S i) (f:=fun w => log⁺ ‖w‖)
    (fun _ _ => posLog_nonneg) hz).trans ((G.log_le i).trans hi)
  rw [posLog_eq_log_max_one (norm_nonneg z),log_le_iff_le_exp (by positivity)] at hh
  exact (le_max_right _ _).trans hh

omit G in
lemma log_distance_bound (x y : ℂ) (hne : x ≠ y) :
    log ‖x-y‖ ≤ 1 + log⁺ ‖x‖ + log⁺ ‖y‖ := by
  let u := max 1 ‖x‖
  let v := max 1 ‖y‖
  have hu : 1 ≤ u := le_max_left _ _
  have hv : 1 ≤ v := le_max_left _ _
  have hp : 0 < u := one_pos.trans_le hu
  have hq : 0 < v := one_pos.trans_le hv
  have hx : ‖x‖ ≤ u*v :=
    (le_max_right _ _).trans (le_mul_of_one_le_right hp.le hv)
  have hy : ‖y‖ ≤ u*v :=
    (le_max_right _ _).trans (le_mul_of_one_le_left hq.le hu)
  have hnorm : ‖x-y‖ ≤ 2 * (u*v) := by
    rw [two_mul]
    exact (norm_sub_le _ _).trans (add_le_add hx hy)
  have ht := log_le_log (norm_pos_iff.mpr (sub_ne_zero.mpr hne)) hnorm
  rw [log_mul (by norm_num) (by positivity), log_mul hp.ne' hq.ne'] at ht
  rw [posLog_eq_log_max_one (norm_nonneg _),posLog_eq_log_max_one (norm_nonneg _)]
  change _ ≤ 1 + log u + log v
  linarith [log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)]

/-- Explicit pairwise bound in terms of the two complexities.
It costs only one factor d+h per block, independently of root sizes. -/
theorem distance_product {i j : ι} {z w : ℂ} (hij : i ≠ j)
    (hz : z ∈ S i) (hw : w ∈ S j) :
    exp (1 - complexity S ell i * complexity S ell j) ≤ dist z w := by
  have hn (x : ℂ) (hx : x ∈ S i) (y : ℂ) (hy : y ∈ S j) : x ≠ y :=
    fun h => disjoint_left.mp (G.disj i j hij) hx (h.symm ▸ hy)
  have hd (x : ℂ) (hx : x ∈ S i) (y : ℂ) (hy : y ∈ S j) :
      0 ≤ 1 + log⁺ ‖x‖ + log⁺ ‖y‖ - log ‖x-y‖ :=
    sub_nonneg.mpr (log_distance_bound x y (hn x hx y hy))
  have he : 1 + log⁺ ‖z‖ + log⁺ ‖w‖ - log ‖z-w‖ ≤
      ∑ x ∈ S i, ∑ y ∈ S j, (1 + log⁺ ‖x‖ + log⁺ ‖y‖ - log ‖x-y‖) :=
    (single_le_sum (hd z hz) hw).trans
      (single_le_sum (fun x hx => sum_nonneg (hd x hx)) hz)
  simp only [sum_sub_distrib, sum_add_distrib, sum_const, nsmul_eq_mul,
    ← Finset.mul_sum, mul_one] at he
  have hb := G.block i j
  unfold TracePoisson.integralBlock at hb
  have h₁ := add_nonneg (G.nn i) (sum_nonneg (s:=S i) (f:=fun x => log⁺ ‖x‖)
    fun _ _ => posLog_nonneg)
  have h₂ := add_nonneg (G.nn j) (sum_nonneg (s:=S j) (f:=fun x => log⁺ ‖x‖)
    fun _ _ => posLog_nonneg)
  rw [dist_eq_norm, ← le_log_iff_exp_le (norm_pos_iff.mpr (sub_ne_zero.mpr (hn z hz w hw)))]
  unfold complexity
  linarith only [he,hb,mul_nonneg h₁ h₂,
    show 0 ≤ log⁺ ‖z‖ from posLog_nonneg,show 0 ≤ log⁺ ‖w‖ from posLog_nonneg]

theorem distance_lower {i j : ι} {z w : ℂ} (hij : i ≠ j)
    {L : ℝ} (hi : complexity S ell i ≤ L) (hj : complexity S ell j ≤ L)
    (hz : z ∈ S i) (hw : w ∈ S j) :
    exp (1-L*L) ≤ dist z w := by
  refine le_trans ?_ (G.distance_product hij hz hw)
  exact exp_le_exp.mpr (sub_le_sub_left (mul_le_mul hi hj ((G.nn j).trans (ell_le (S:=S) (ell:=ell) j))
    ((G.nn i).trans ((ell_le (S:=S) (ell:=ell) i).trans hi))) _)

theorem finite (L : ℝ) : {i | complexity S ell i ≤ L}.Finite := by
  by_contra h
  let s := {i | complexity S ell i ≤ L}
  let f : ℕ ↪ s := Set.Infinite.natEmbedding s h
  choose z hz using G.ne
  let x (n : ℕ) := z (f n).val
  have hk (n : ℕ) : x n ∈ Metric.closedBall (0:ℂ) (exp L) := by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact G.root_bound (hz _) (f n).property
  obtain ⟨y,_,φ,hφ,hy⟩ := (isCompact_closedBall _ _).tendsto_subseq hk
  obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp hy.cauchySeq
    (exp (1-L*L)) (exp_pos _)
  have hi : (f (φ N)).val ≠ (f (φ (N+1))).val :=
    fun hh => (Nat.ne_of_lt (Nat.lt_succ_self N))
      (hφ.injective (f.injective (Subtype.ext hh)))
  exact (not_lt_of_ge (G.distance_lower hi (f (φ N)).property
    (f (φ (N+1))).property (hz _) (hz _))) (hN N le_rfl (N+1) (Nat.le_succ N))

theorem countable : Countable ι := local_countable G.finite

end Config
#print axioms Config.distance_product
#print axioms Config.distance_lower
#print axioms Config.finite
#print axioms Config.countable
end RootSplit.Circle
