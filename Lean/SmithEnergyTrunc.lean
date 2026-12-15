import SmithEnergyGram

/-!
The real restriction of the truncated tensor kernel. A positive finite
Gram decomposition makes the preceding determinant theorem applicable.
-/
noncomputable section
open MeasureTheory Real TraceConsequences Filter LogKernel TraceEmbedding
open scoped Classical Topology ENNReal
namespace SmithEnergy

def a (x : ℝ) := log (d (x:ℂ))
def trunc (N : ℕ) (p : ℝ × ℝ) := tail N ((p.1:ℂ),(p.2:ℂ))
def L (p : ℝ × ℝ) := a p.1 + a p.2 - 2 * log |p.1-p.2|

abbrev Index (N : ℕ) := Σ j : Fin N, Fin (j.val+1) → Fin 6

def feature {N : ℕ} (w : Index N) (x : ℝ) :=
  mon w.2 (x:ℂ) / Real.sqrt (w.1.val + 1 : ℝ)

lemma feature_eq (N : ℕ) (x y : ℝ) : kernel (@feature N) x y = trunc N (x,y) := by
  unfold kernel trunc tail
  rw [Fintype.sum_sigma,← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro j hj
  dsimp only
  rw [kpow,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro w hw
  simp only [feature,div_mul_div_comm,← pow_two,Real.sq_sqrt (show (0:ℝ) ≤ j.val+1 by positivity)]

lemma cont_d : Continuous (d : ℂ → ℝ) := by unfold d; fun_prop
lemma cont_a : Continuous a :=
  (cont_d.comp Complex.continuous_ofReal).log (fun _ => (dp _).ne')

lemma cont_v (i : Fin 6) : Continuous (v i) := by
  have hd := cont_d
  unfold v
  split_ifs <;> exact Continuous.div (by fun_prop) hd (fun x => (dp x).ne')

lemma cont_mon {k : ℕ} (w : Fin k → Fin 6) : Continuous (mon w) := by
  unfold mon
  exact continuous_finsetProd _ (fun i _ => cont_v _)

lemma cont_feature {N : ℕ} (w : Index N) : Continuous (feature w) :=
  ((cont_mon w.2).comp Complex.continuous_ofReal).div_const _

lemma meas_trunc (n : ℕ) : Measurable (trunc n) := by
  have h : Continuous (fun p : ℝ×ℝ => kernel (@feature n) p.1 p.2) := by
    unfold kernel
    exact continuous_finsetSum _ (fun w _ =>
      ((cont_feature w).comp continuous_fst).mul ((cont_feature w).comp continuous_snd))
  simpa only [feature_eq] using h.measurable

lemma a_int {μ : Measure ℝ} (hm : admissible μ) : Integrable a μ := by
  have hg := TraceEmbedding.tail_int hm.2.1
  have h : Measurable (fun x : ℂ => log (d x)) := cont_d.measurable.log
  rw [emb,integrable_map_measure h.aestronglyMeasurable Complex.measurable_ofReal.aemeasurable] at hg
  exact hg

lemma feature_int (μ : Measure ℝ) [IsProbabilityMeasure μ] {N : ℕ} (w : Index N) :
    Integrable (feature w) μ := by
  have hg := LogKernel.mon_int (emb μ) w.2
  rw [emb,integrable_map_measure (cont_mon _).measurable.aestronglyMeasurable
    Complex.measurable_ofReal.aemeasurable] at hg
  exact hg.div_const _

lemma trunc_int (μ : Measure ℝ) [IsProbabilityMeasure μ] (N : ℕ) :
    Integrable (trunc N) (μ.prod μ) := by
  have h : Integrable (fun p : ℝ×ℝ => kernel (@feature N) p.1 p.2) (μ.prod μ) :=
    integrable_finsetSum _ (fun w _ => (feature_int μ w).mul_prod (feature_int μ w))
  simpa only [feature_eq] using h

lemma trunc_nonneg (N : ℕ) (p : ℝ×ℝ) : 0 ≤ trunc N p := by
  unfold trunc tail
  apply Finset.sum_nonneg
  intro j _
  exact div_nonneg (pow_nonneg (K_nn _ _) _) (by positivity)

lemma trunc_mono (p : ℝ×ℝ) : Monotone (fun n => trunc n p) := by
  intro n m h
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h)
    (fun j _ _ => div_nonneg (pow_nonneg (K_nn _ _) _) (by positivity))

lemma lift_eq (x y : ℝ) : lift ((x:ℂ),(y:ℂ)) = L (x,y) := by
  simp [lift,L,a,← Complex.ofReal_sub]

lemma trunc_limit {x y : ℝ} (h : x ≠ y) :
    Tendsto (fun n => trunc n (x,y)) atTop (𝓝 (L (x,y))) := by
  rw [← lift_eq]
  exact tail_limit (p := ((x:ℂ),(y:ℂ))) (Complex.ofReal_injective.ne h)

lemma feature_diag (N : ℕ) (x : ℝ) :
    kernel (@feature N) x x ≤ a x + a x + N := by
  have hx : 0 ≤ a x := Real.log_nonneg (le_add_of_nonneg_right (sq_nonneg _))
  rw [feature_eq]
  have hn : trunc N (x,x) ≤ ∑ _j ∈ Finset.range N, (1:ℝ) := by
    unfold trunc tail
    apply Finset.sum_le_sum
    intro j _
    simp only [K,sub_self,norm_zero,zero_pow (by decide : 2≠0),zero_div,sub_zero,one_pow]
    exact (div_le_one (by positivity)).mpr (by simp)
  simp at hn
  linarith

theorem trunc_le (N : ℕ) {μ : Measure ℝ} (hm : admissible μ) (hk : IsCompact μ.support) :
    (∫ p, trunc N p ∂μ.prod μ) ≤ 2 * ∫ x, a x ∂μ := by
  have := hm.1
  have hh (x y : ℝ) (h : x ≠ y) : 2 * log |x-y| ≤ a x + a y - kernel (@feature N) x y := by
    have he := (trunc_mono (x,y)).ge_of_tendsto (trunc_limit h) N
    rw [feature_eq]
    simp only [L] at he
    linarith
  have g := gram_mass hm hk (a_int hm) cont_a (feature_int μ) cont_feature hh _ (feature_diag N)
  simpa only [feature_eq] using g

#print axioms feature_eq
#print axioms trunc_le
end SmithEnergy
