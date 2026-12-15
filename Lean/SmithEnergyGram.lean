import SmithEnergyDet

/-!
Finite positive definite kernels, weighted Vandermonde upper bounds,
and the arithmetic inequality for every finite Gram truncation.
-/
noncomputable section
open MeasureTheory Real Matrix TraceConsequences Filter
open scoped Classical Topology
namespace SmithEnergy

variable {n : ℕ} {μ : Measure ℝ} {F : Type*} [Fintype F]

lemma log_vdm {u : Fin n → ℝ} (hi : Function.Injective u) :
    2 * log |(vandermonde u).det| = ∑ i, ∑ j, log |u i-u j| := by
  have hd (i : Fin n) (j : Fin n) (hj : j ∈ Finset.Ioi i) : |u j - u i| ≠ 0 :=
    (abs_pos.mpr (sub_ne_zero.mpr (hi.ne (Finset.mem_Ioi.mp hj).ne'))).ne'
  rw [det_vandermonde,Finset.abs_prod]
  simp_rw [Finset.abs_prod]
  rw [Real.log_prod (fun i _ => Finset.prod_ne_zero_iff.mpr (hd i))]
  simp_rw [Real.log_prod (hd _),← Finset.filter_lt_eq_Ioi,Finset.sum_filter]
  rw [two_mul]
  conv_lhs => rhs; rw [Finset.sum_comm]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rcases lt_trichotomy i j with h | h | h
  · rw [if_pos h,if_neg h.not_gt,add_zero,abs_sub_comm]
  · simp [h]
  · rw [if_neg h.not_gt,if_pos h,zero_add]

lemma weighted_log (q : ℝ → ℝ) {u : Fin n → ℝ} (hi : Function.Injective u) :
    log |(weighted q u).det| = -(n:ℝ) * ∑ i, q (u i) + log |(vandermonde u).det| := by
  rw [det_formula,abs_mul,abs_of_pos (Finset.prod_pos (fun _ _ => exp_pos _)),
    log_mul (Finset.prod_ne_zero_iff.mpr (fun _ _ => (exp_pos _).ne'))
      (abs_pos.mpr (det_vandermonde_ne_zero_iff.mpr hi)).ne',
    Real.log_prod (fun _ _ => (exp_pos _).ne')]
  simp only [log_exp,Finset.mul_sum]

/-- A finite collection of continuous functions with an integrable Gram kernel. -/
def kernel (f : F → ℝ → ℝ) (x y : ℝ) := ∑ a, f a x * f a y
def avg (μ : Measure ℝ) (f : F → ℝ → ℝ) (a : F) := ∫ x, f a x ∂μ
def mass (μ : Measure ℝ) (f : F → ℝ → ℝ) := ∑ a, (avg μ f a)^2
def lin (μ : Measure ℝ) (f : F → ℝ → ℝ) (x : ℝ) := ∑ a, f a x * avg μ f a

lemma gram_bound (μ : Measure ℝ) (f : F → ℝ → ℝ) (u : Fin n → ℝ) :
    2*(n:ℝ) * ∑ i, lin μ f (u i) - (n:ℝ)^2 * mass μ f ≤ ∑ i, ∑ j, kernel f (u i) (u j) := by
  unfold lin mass kernel
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := fun i a => f a (u i) * avg μ f a)]
  have he : (∑ i, ∑ j, ∑ a, f a (u i)*f a (u j)) =
      ∑ a, (∑ i, f a (u i)) * (∑ j, f a (u j)) := by
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm (f := fun a i => ∑ j, f a (u i) * f a (u j))]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
  rw [he,Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro a _
  rw [← Finset.sum_mul]
  nlinarith [sq_nonneg ((∑ i, f a (u i)) - n * avg μ f a)]

lemma mass_eq (f : F → ℝ → ℝ) (hi : ∀ a, Integrable (f a) μ) [IsProbabilityMeasure μ] :
    (∫ p : ℝ × ℝ, kernel f p.1 p.2 ∂μ.prod μ) = mass μ f := by
  unfold kernel mass avg
  rw [integral_finsetSum _ (fun a _ => (hi a).mul_prod (hi a))]
  simp_rw [integral_prod_mul,pow_two]

def center (μ : Measure ℝ) (a : ℝ → ℝ) (f : F → ℝ → ℝ) (x : ℝ) :=
  (a x - lin μ f x - (∫ y, a y ∂μ) + mass μ f) / 2

lemma center_prop [IsProbabilityMeasure μ] {a : ℝ → ℝ} (ha : Integrable a μ)
    {f : F → ℝ → ℝ} (hi : ∀ b, Integrable (f b) μ) :
    Integrable (center μ a f) μ ∧ (∫ x, center μ a f x ∂μ) = 0 := by
  have hlin : Integrable (lin μ f) μ := integrable_finsetSum _
    (fun b _ => (hi b).mul_const _)
  have he : (∫ x, lin μ f x ∂μ) = mass μ f := by
    unfold lin mass avg
    rw [integral_finsetSum _ (fun b _ => (hi b).mul_const _)]
    simp_rw [integral_mul_const,pow_two]
  refine ⟨(((ha.sub hlin).sub (integrable_const _)).add (integrable_const _)).div_const _,?_⟩
  unfold center
  rw [integral_div,integral_add (by exact (ha.sub hlin).sub (integrable_const _)) (integrable_const _),
    integral_sub (by exact ha.sub hlin) (integrable_const _),integral_sub ha hlin,he]
  simp [probReal_univ]

lemma upper (μ : Measure ℝ) (a : ℝ → ℝ) (f : F → ℝ → ℝ)
    (h : ∀ x y, x ≠ y → 2 * log |x-y| ≤ a x + a y - kernel f x y)
    (B : ℝ) (hd : ∀ x, kernel f x x ≤ a x + a x + B)
    {u : Fin n → ℝ} (hi : Function.Injective u) :
    4 * log |(weighted (center μ a f) u).det| ≤
      (n:ℝ)^2 * (2 * (∫ x, a x ∂μ) - mass μ f) + n*B := by
  have hp (i j : Fin n) :
      2*log |u i-u j| ≤ a (u i) + a (u j) - kernel f (u i) (u j) + if i = j then B else 0 := by
    by_cases he : i = j
    · subst j
      simp only [sub_self,abs_zero,log_zero,mul_zero,if_true]
      linarith [hd (u i)]
    simpa only [if_neg he,add_zero] using h _ _ (hi.ne he)
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    Finset.sum_le_sum (s := Finset.univ) (fun j _ => hp i j))
  simp only [← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_sub_distrib,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    Finset.sum_ite_eq,Finset.mem_univ,if_true] at hs
  rw [← log_vdm hi] at hs
  rw [weighted_log _ hi]
  unfold center
  simp only [← Finset.sum_div,Finset.sum_add_distrib,Finset.sum_sub_distrib,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  linarith [gram_bound μ f u]
lemma small_error (C B : ℝ)
    (h : ∀ n : ℕ, 0 < n → -4 * (n * log (2*n)) ≤ (n:ℝ)^2*C + n*B) : 0 ≤ C := by
  have hn : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have ht : Tendsto (fun n : ℕ => log (n:ℝ) / n) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp hn
  have hl : Tendsto (fun n : ℕ => (-(4*log 2+B))/(n:ℝ) - 4*(log (n:ℝ) / n))
      atTop (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x := -(4*log 2+B))).div_atTop hn).sub (ht.const_mul 4)
  apply le_of_tendsto hl
  filter_upwards [eventually_gt_atTop 0] with n hn0
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn0
  have hx := h n hn0
  rw [Real.log_mul two_ne_zero hn'.ne'] at hx
  field_simp
  apply le_of_mul_le_mul_left _ hn'
  linarith

theorem gram_mass (hm : admissible μ) (hk : IsCompact μ.support)
    {a : ℝ → ℝ} (ha : Integrable a μ) (hca : Continuous a)
    {f : F → ℝ → ℝ} (hi : ∀ b, Integrable (f b) μ) (hcf : ∀ b, Continuous (f b))
    (h : ∀ x y, x ≠ y → 2 * log |x-y| ≤ a x + a y - kernel f x y)
    (B : ℝ) (hd : ∀ x, kernel f x x ≤ a x + a x + B) :
    (∫ p : ℝ × ℝ, kernel f p.1 p.2 ∂μ.prod μ) ≤ 2 * ∫ x, a x ∂μ := by
  have := hm.1
  rw [mass_eq _ hi,← sub_nonneg]
  apply small_error _ B
  intro n hn
  obtain ⟨hc,hz⟩ := center_prop ha hi
  have hcont : Continuous (center μ a f) := by
    unfold center lin
    fun_prop
  obtain ⟨u,_,hinj,hlo⟩ := det_lower hm hn _ hcont hc hz
    (isCompact_Icc.union hk) Set.subset_union_left Set.subset_union_right
  linarith [upper μ a f h B hd hinj]

#print axioms log_vdm
#print axioms gram_bound
#print axioms upper
#print axioms gram_mass
end SmithEnergy
