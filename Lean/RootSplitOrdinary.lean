import RootSplitEnergy
import TraceEmbedding

/-! The root splitting theorem for (subfamilies of) ordinary polynomial
duals. The trace objective is evaluated before regularization. -/
noncomputable section
open MeasureTheory Filter Finset Real TraceRoots TraceEmbedding
open scoped Topology Classical ENNReal

namespace RootSplit.Circle

variable {ι : Type*} {μ : Measure ℝ} [IsProbabilityMeasure μ]

lemma avg_average (hm : TraceSupport.Arithmetic μ) (e : ι ↪ P)
    {y : ℝ} (hy : 0 < y) (i : ι) :
    avg (emb μ) (fun j => rootsOf (e j)) (fun j => logLead (e j)) (y^2) i =
      TraceBridge.average μ (e i) y := by
  have h := mixed_sum hm (e i) hy
  simp_rw [TraceCircleMeasure.mixed_energy (emb μ) (first_int hm) _
    (show 0 < y^2 by positivity)] at h
  rw [avg, h, add_sub_cancel]

variable [NullSingletonClass μ] {a : ℕ → ι → ℝ} {β H : ι → ℝ} {C : ℝ}

/-- Any weak limit of the root measures of subfamilies of ordinary
near-optimal duals splits into its fixed polynomial atoms and a multiple
of the primal measure. Only the complexity budget, coefficient and weak
convergence and the unregularized arithmetic and dual data are required. -/
theorem ordinary_decomposition (e : ι ↪ P)
    (B : Budget a β (degree (centers fun i => rootsOf (e i))) H C)
    (hm : TraceSupport.Arithmetic μ) (hi : TraceGood.finiteLog μ)
    (hE : 0 ≤ TraceEmbedding.energy μ)
    {ρ : FiniteMeasure ℂ} (hρ : Tendsto B.whole atTop (𝓝 ρ))
    {A : ℕ → Finset P} {W : ℕ → P → ℝ} {b : ℕ → ℝ}
    (ho : ∀ n, TraceArcsine.Ordinary (A n) (W n) (b n))
    (hs : ∀ n, TraceBridge.Separated (A n))
    (ha : ∀ n i, a n i ≠ 0 → e i ∈ A n ∧ a n i = W n (e i))
    (hb : Tendsto b atTop (𝓝 (∫ x : ℝ, x ∂μ))) :
    0 ≤ B.residualMass ρ ∧
    (ρ : Measure ℂ) = (Measure.sum fun i => ENNReal.ofReal (β i) •
      ∑ z ∈ rootsOf (e i), Measure.dirac z) + ENNReal.ofReal (B.residualMass ρ) • emb μ ∧
    B.residualMass ρ * TraceEmbedding.energy μ = 0 := by
  let t (n : ℕ) := ((A n).preimage e e.injective.injOn).filter fun i => a n i ≠ 0
  have hmem (n : ℕ) (i : ι) (hi' : i ∈ t n) : e i ∈ A n ∧ a n i = W n (e i) :=
    ha n i (mem_filter.mp hi').2
  have hz (n : ℕ) (i : ι) (hi' : i ∉ t n) : a n i = 0 := by
    by_contra h
    exact hi' (mem_filter.mpr ⟨mem_preimage.mpr (ha n i h).1, h⟩)
  have hsep (n : ℕ) (i : ι) (h1 : i ∈ t n) (j : ι) (h2 : j ∈ t n) (hne : i ≠ j) :
      Disjoint (rootsOf (e i)) (rootsOf (e j)) :=
    hs n _ (hmem n i h1).1 _ (hmem n j h2).1 (e.injective.ne hne)
  have hc (n : ℕ) (i : ι) (h1 : i ∈ t n) (j : ι) (h2 : j ∈ t n) :
      TracePoisson.integralBlock (rootsOf (e i)) (rootsOf (e j))
        (logLead (e i)) (logLead (e j)) := by
    have hp := (hmem n i h1).1
    have hq := (hmem n j h2).1
    by_cases h : i = j
    · subst j
      exact diagonal _ ((ho n).nonzero _ hp) ((ho n).simple _ hp)
    exact TraceRoots.cross _ _ ((ho n).nonzero _ hp) ((ho n).nonzero _ hq)
      ((ho n).simple _ hp) ((ho n).simple _ hq) (hsep n i h1 j h2 h)
  have he := hb.const_sub (∫ x : ℝ, x ∂μ)
  rw [sub_self] at he
  rw [← emb_energy μ] at hE ⊢
  refine selected_decomposition B (first_int hm) (tail_int hm) (emb_good hi) hE hρ
    t hz hsep hc he (L:=TraceSupport.C) ?_
  intro n s hst
  have ht : s.map e ⊆ A n := by
    intro p hp
    obtain ⟨i,hi',rfl⟩ := mem_map.mp hp
    exact (hmem n i (hst hi')).1
  have hy : 0 < cutoff a β n := exp_pos _
  have hu := TraceBridge.mixed_le hm (ho n) ht hy
  rw [TraceBridge.mixed,sum_map] at hu
  refine le_trans (le_of_eq ?_) hu
  refine sum_congr rfl fun i hi' => ?_
  rw [(hmem n i (hst hi')).2,radius,avg_average hm e hy]

#print axioms ordinary_decomposition


/-- Every fixed factor carrying positive limiting weight is active at
every matching arithmetic optimizer. No energy assumption is needed. -/
theorem ordinary_saturation (e : ι ↪ P)
    (B : Budget a β (degree (centers fun i => rootsOf (e i))) H C)
    (hm : TraceSupport.Arithmetic μ)
    {A : ℕ → Finset P} {W : ℕ → P → ℝ} {b : ℕ → ℝ}
    (ho : ∀ n, TraceArcsine.Ordinary (A n) (W n) (b n))
    (ha : ∀ n i, a n i ≠ 0 → e i ∈ A n ∧ a n i = W n (e i))
    (hb : Tendsto b atTop (𝓝 (∫ x : ℝ, x ∂μ))) (i : ι) (hp : 0 < β i) :
    (∫ x : ℝ, log ‖Polynomial.aeval (x:ℂ) (e i)‖ ∂μ) = 0 := by
  have hev := (B.point i).eventually (lt_mem_nhds hp)
  obtain ⟨n₀,hn₀⟩ := hev.exists
  have hne := (ho n₀).nonzero _ (ha n₀ i (ne_of_gt hn₀)).1
  have hδ := (hb.const_sub (∫ x : ℝ, x ∂μ)).add (B.cutoff_limit.const_mul TraceSupport.C)
  rw [sub_self,mul_zero,add_zero] at hδ
  let T := ∫ x : ℝ, log ‖Polynomial.aeval (x:ℂ) (e i)‖ ∂μ
  refine le_antisymm (nonpos_of_mul_nonpos_right ?_ hp) (hm.lower _ hne)
  refine le_of_tendsto_of_tendsto ((B.point i).mul_const T) hδ ?_
  filter_upwards [hev] with n hn
  obtain ⟨hm',ha'⟩ := ha n i (ne_of_gt hn)
  have hy : 0 < cutoff a β n := exp_pos _
  change a n i * T ≤ _
  rw [ha']
  refine le_trans ?_ (TraceBridge.single_le hm (ho n) hm' hy)
  apply mul_le_mul_of_nonneg_left _ ((ho n).nonneg _ hm')
  apply integral_mono_ae (hm.finite _ hne) (TraceBridge.cut_integrable hm _ hy)
  filter_upwards [TraceSupport.ae_regular (ho n)] with x hx
  have hh := regularValue_le (e i) hne ((ho n).simple _ hm') x _ hy
  rwa [regularValue,if_neg (hx _ hm')] at hh

/-- Uniqueness whenever the residual mass is positive, for arbitrary
two decompositions with common atoms. -/
theorem split_unique {M R : Measure ℂ} [IsFiniteMeasure M] {m : ℝ}
    {ν τ : Measure ℂ} (hm : 0 < m)
    (h : R = M + ENNReal.ofReal m • ν)
    (h' : R = M + ENNReal.ofReal m • τ) : ν = τ := by
  apply scale_cancel hm
  change ENNReal.ofReal m • ν = ENNReal.ofReal m • τ
  have he := congrArg (fun w : Measure ℂ => w - M) (h.symm.trans h')
  simpa only [add_comm M,Measure.add_sub_cancel] using he

theorem ordinary_unique (e : ι ↪ P)
    (B : Budget a β (degree (centers fun i => rootsOf (e i))) H C)
    (hm : TraceSupport.Arithmetic μ) (hi : TraceGood.finiteLog μ)
    (hE : 0 ≤ TraceEmbedding.energy μ)
    {ν : Measure ℝ} [IsProbabilityMeasure ν] [NullSingletonClass ν]
    (hm' : TraceSupport.Arithmetic ν) (hi' : TraceGood.finiteLog ν)
    (hE' : 0 ≤ TraceEmbedding.energy ν)
    {ρ : FiniteMeasure ℂ} (hρ : Tendsto B.whole atTop (𝓝 ρ))
    {A : ℕ → Finset P} {W : ℕ → P → ℝ} {b : ℕ → ℝ}
    (ho : ∀ n, TraceArcsine.Ordinary (A n) (W n) (b n))
    (hs : ∀ n, TraceBridge.Separated (A n))
    (ha : ∀ n i, a n i ≠ 0 → e i ∈ A n ∧ a n i = W n (e i))
    (hb : Tendsto b atTop (𝓝 (∫ x : ℝ, x ∂μ)))
    (hb' : Tendsto b atTop (𝓝 (∫ x : ℝ, x ∂ν)))
    (hp : 0 < B.residualMass ρ) : μ = ν := by
  exact emb_injective (split_unique (M:=(B.limitAtoms : Measure ℂ)) hp
    (ordinary_decomposition e B hm hi hE hρ ho hs ha hb).2.1
    (ordinary_decomposition e B hm' hi' hE' hρ ho hs ha hb').2.1)

#print axioms ordinary_saturation
#print axioms split_unique
#print axioms ordinary_unique

end RootSplit.Circle
