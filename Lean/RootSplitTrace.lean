import RootSplitOrdinary
import RootSplitCompact

/-! Extraction and decomposition of ordinary trace-dual root measures.
The arcsine inequality supplies the entire budget. Integer interpolation
at nonnegative integers gives finite sublevels without any global
separation assumption across distinct rows. -/
noncomputable section
open MeasureTheory Filter Finset Real TraceRoots TraceArcsine TraceEmbedding
open scoped Topology Classical ENNReal

namespace RootSplit.Circle

def height (p : P) : ℝ := (p.natDegree:ℝ) + 3 * polyJ p
def allowance : ℝ := 8 / log 2 + 24

lemma J_nonnegative (z : ℂ) : 0 ≤ J z :=
  add_nonneg (add_nonneg (log_nonneg (by norm_num)) posLog_nonneg) posLog_nonneg

lemma polyJ_nonnegative {p : P} (hp : p ≠ 0) : 0 ≤ polyJ p :=
  add_nonneg (lead_nonneg hp) (sum_nonneg fun z _ => J_nonnegative z)

lemma height_degree {p : P} (hp : p ≠ 0) : (p.natDegree:ℝ) ≤ height p :=
  le_add_of_nonneg_right (mul_nonneg (by norm_num) (polyJ_nonnegative hp))

lemma height_log {p : P} (hp : p ≠ 0) :
    (∑ z ∈ rootsOf p, log⁺ ‖z‖) ≤ height p := by
  have h (z : ℂ) : log⁺ ‖z‖ ≤ 3 * J z := by
    rcases le_or_gt |‖z‖| 1 with h | h
    · rw [(posLog_eq_zero_iff _).mpr h]
      exact mul_nonneg (by norm_num) (J_nonnegative z)
    · rw [posLog_eq_log h.le]
      have hz : ((0:ℝ):ℂ) ≠ z := by
        intro he
        norm_num [← he] at h
      simpa using J_upper z 0 le_rfl hz
  have hu := sum_le_sum (s:=rootsOf p) fun z _ => h z
  rw [← Finset.mul_sum] at hu
  unfold height polyJ
  linarith [lead_nonneg hp, Nat.cast_nonneg (α:=ℝ) p.natDegree]

lemma height_eval {p : P} (hp : p ≠ 0) (hn : (p.aroots ℂ).Nodup)
    {D : ℕ} (hd : height p ≤ D) {k : ℕ} (hk : k < D) :
    |((p.eval (k:ℤ) : ℤ):ℝ)| ≤ exp (D * log (1+D:ℝ) + D) := by
  have he : Polynomial.aeval ((k:ℝ):ℂ) p = ((p.eval (k:ℤ) : ℤ):ℂ) := by
    rw [Complex.ofReal_natCast, Polynomial.aeval_def,
      Polynomial.eval₂_eq_eval_map, Polynomial.eval_natCast_map]
    rfl
  rw [← Complex.norm_intCast, ← he]
  by_cases hz : Polynomial.aeval ((k:ℝ):ℂ) p = 0
  · rw [hz,norm_zero]
    exact (exp_pos _).le
  rw [← log_le_iff_le_exp (norm_pos_iff.mpr hz)]
  refine le_trans (logP_upper hp hn k (by positivity) hz) (add_le_add ?_ ?_)
  · exact mul_le_mul ((height_degree hp).trans hd)
      (log_le_log (by positivity) (add_le_add_right (by exact_mod_cast hk.le) _))
      (log_nonneg (by simp)) (by positivity)
  · unfold height at hd
    linarith [Nat.cast_nonneg (α:=ℝ) p.natDegree]

variable {ι : Type*}

/-- Finite sublevels using only evaluations at 0,...,D-1 and integrality. -/
lemma finite_height (e : ι ↪ P)
    (hp : ∀ i, e i ≠ 0) (hn : ∀ i, ((e i).aroots ℂ).Nodup) (L : ℝ) :
    {i | height (e i) ≤ L}.Finite := by
  obtain ⟨D,hD⟩ := exists_nat_gt L
  obtain ⟨M,hM⟩ := exists_nat_gt (exp (D * log (1+D:ℝ) + D))
  let f (i : ι) (k : Fin D) := (e i).eval (k.val:ℤ)
  have hs : (Set.univ.pi fun _ : Fin D => Set.Icc (-(M:ℤ)) M).Finite :=
    Set.Finite.pi (fun _ => Set.finite_Icc _ _)
  have hdeg (i : ι) (hi : height (e i) ≤ L) : (e i).natDegree < D := by
    exact_mod_cast lt_of_le_of_lt ((height_degree (hp i)).trans hi) hD
  refine Set.Finite.of_finite_image (f:=f) (hs.subset ?_) ?_
  · rintro _ ⟨i,hi,rfl⟩
    refine Set.mem_pi.mpr fun k _ => ?_
    have h := (height_eval (hp i) (hn i) (le_trans hi hD.le) k.isLt).trans hM.le
    change -(M:ℤ) ≤ (e i).eval (k.val:ℤ) ∧ (e i).eval (k.val:ℤ) ≤ (M:ℤ)
    exact_mod_cast abs_le.mp h
  · intro i hi j hj he
    have hinj : Function.Injective (fun k : Fin D => (k.val:ℤ)) := by
      intro k l h
      change (k.val:ℤ) = (l.val:ℤ) at h
      exact Fin.ext (by exact_mod_cast h)
    apply e.injective
    apply Polynomial.eq_of_natDegree_lt_card_of_eval_eq _ _ hinj (congrFun he)
    rw [Fintype.card_fin]
    exact max_lt (hdeg i hi) (hdeg j hj)

lemma ordinary_budget {A : Finset P} {W : P → ℝ} {b : ℝ} (ho : Ordinary A W b) :
    ∑ p ∈ A, W p * height p ≤ allowance := by
  have he (p : P) : W p * height p = p.natDegree * W p + 3 * (W p * polyJ p) := by
    unfold height
    ring
  simp_rw [he]
  rw [sum_add_distrib, ← Finset.mul_sum, allowance]
  exact add_le_add (degree_bound ho) (by linarith [budget ho,ho.base])

lemma sublist_budget (e : ι ↪ P) {A : Finset P} {W : P → ℝ} {b : ℝ}
    {a : ι → ℝ} (ho : Ordinary A W b)
    (ha : ∀ i, a i ≠ 0 → e i ∈ A ∧ a i = W (e i)) (t : Finset ι) :
    ∑ i ∈ t, a i * height (e i) ≤ allowance := by
  let u := t.filter fun i => a i ≠ 0
  have hu : u.map e ⊆ A := by
    intro p hp
    obtain ⟨i,hi,rfl⟩ := mem_map.mp hp
    exact (ha i (mem_filter.mp hi).2).1
  have hl : ∑ p ∈ u.map e, W p * height p ≤ allowance := by
    refine (sum_le_sum_of_subset_of_nonneg hu (fun p hp _ => ?_)).trans (ordinary_budget ho)
    exact mul_nonneg (ho.nonneg _ hp)
      ((Nat.cast_nonneg _).trans (height_degree (ho.nonzero _ hp)))
  rw [sum_map] at hl
  have hz : ∑ i ∈ u, a i * height (e i) = ∑ i ∈ t, a i * height (e i) := by
    refine sum_subset (filter_subset _ _) fun i hi h => ?_
    have h₀ : a i = 0 := by_contra fun h₀ => h (mem_filter.mpr ⟨hi,h₀⟩)
    rw [h₀,zero_mul]
  rw [← hz]
  refine le_trans (le_of_eq ?_) hl
  exact sum_congr rfl fun i hi => by rw [(ha i (mem_filter.mp hi).2).2]

#print axioms height_log
#print axioms finite_height
#print axioms sublist_budget

variable {a : ℕ → ι → ℝ} {A : ℕ → Finset P} {W : ℕ → P → ℝ} {b : ℕ → ℝ}

theorem ordinary_extract (e : ι ↪ P)
    (hp : ∀ i, 0 < (e i).natDegree) (hn : ∀ i, ((e i).aroots ℂ).Nodup)
    (ho : ∀ n, Ordinary (A n) (W n) (b n))
    (ha : ∀ n i, a n i ≠ 0 → e i ∈ A n ∧ a n i = W n (e i)) :
    ∃ (φ : ℕ → ℕ) (β : ι → ℝ) (ρ : FiniteMeasure ℂ)
      (B : Budget (a ∘ φ) β (degree (centers fun i => rootsOf (e i)))
         (fun i => height (e i)) allowance),
      StrictMono φ ∧ Tendsto B.whole atTop (𝓝 ρ) := by
  have hne (i : ι) : e i ≠ 0 := by
    intro h
    simpa only [h,Polynomial.natDegree_zero,lt_self_iff_false] using hp i
  refine extract ?_ ?_ ?_ (finite_height e hne hn)
    (fun n => sublist_budget e (ho n) (ha n)) (fun i => height_log (hne i))
  · intro n i
    by_cases h : a n i = 0
    · exact h.ge
    · rw [(ha n i h).2]
      exact (ho n).nonneg _ (ha n i h).1
  · intro i
    rw [centers_degree, count_roots (hn i)]
    exact_mod_cast Nat.succ_le_of_lt (hp i)
  · intro i
    rw [centers_degree, count_roots (hn i)]
    exact height_degree (hne i)

/-- Trace specialization of Theorem 2. The output subsequence, limit
coefficients, limiting measure and residual mass are common to all primal
optimizers. Only ordinary, separated finite dual rows and the choice of
subfamilies enter the extraction. -/
theorem ordinary_limits (e : ι ↪ P)
    (hp : ∀ i, 0 < (e i).natDegree) (hn : ∀ i, ((e i).aroots ℂ).Nodup)
    (ho : ∀ n, Ordinary (A n) (W n) (b n))
    (hs : ∀ n, TraceBridge.Separated (A n))
    (ha : ∀ n i, a n i ≠ 0 → e i ∈ A n ∧ a n i = W n (e i)) :
    ∃ (φ : ℕ → ℕ) (β : ι → ℝ) (ρ : FiniteMeasure ℂ)
      (B : Budget (a ∘ φ) β (degree (centers fun i => rootsOf (e i)))
         (fun i => height (e i)) allowance),
      StrictMono φ ∧ Tendsto B.whole atTop (𝓝 ρ) ∧
      (∀ i, Tendsto (fun n => a (φ n) i) atTop (𝓝 (β i))) ∧
      0 ≤ B.residualMass ρ ∧
      ∀ (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ],
        TraceSupport.Arithmetic μ → TraceGood.finiteLog μ →
        0 ≤ TraceEmbedding.energy μ → Tendsto b atTop (𝓝 (∫ x : ℝ, x ∂μ)) →
        (ρ : Measure ℂ) = (Measure.sum fun i => ENNReal.ofReal (β i) •
          ∑ z ∈ rootsOf (e i), Measure.dirac z) +
          ENNReal.ofReal (B.residualMass ρ) • emb μ ∧
        B.residualMass ρ * TraceEmbedding.energy μ = 0 ∧
        ∀ i, 0 < β i → (∫ x : ℝ, log ‖Polynomial.aeval (x:ℂ) (e i)‖ ∂μ) = 0 := by
  obtain ⟨φ,β,ρ,B,hφ,hρ⟩ := ordinary_extract e hp hn ho ha
  refine ⟨φ,β,ρ,B,hφ,hρ,B.point,measureReal_nonneg,?_⟩
  intro μ _ _ hm hi hE hb
  have hh := ordinary_decomposition e B hm hi hE hρ (fun n => ho (φ n))
    (fun n => hs (φ n)) (fun n => ha (φ n)) (hb.comp hφ.tendsto_atTop)
  exact ⟨hh.2.1,hh.2.2,ordinary_saturation e B hm (fun n => ho (φ n))
    (fun n => ha (φ n)) (hb.comp hφ.tendsto_atTop)⟩

#print axioms ordinary_extract
#print axioms ordinary_limits

end RootSplit.Circle
