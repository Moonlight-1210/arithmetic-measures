import ChebResponse

/-!
Uniform testing of weak convergence by families precompact on the unit interval.
The functions and their subsequential limits need only be controlled on [0,1].
-/
noncomputable section
open Real MeasureTheory Filter ChebUnit
open scoped Classical Topology
namespace ChebFamily

def Compact (S : Set (ℝ → ℝ)) : Prop :=
  ∀ g : ℕ → ℝ → ℝ, (∀ n, g n ∈ S) →
    ∃ (u : ℕ → ℕ) (f : ℝ → ℝ), StrictMono u ∧ Continuous f ∧
      TendstoUniformlyOn (g ∘ u) f atTop I

variable {S : Set (ℝ → ℝ)} {g : ℕ → ℝ → ℝ} {f : ℝ → ℝ}
  {σ : ℕ → ProbabilityMeasure ℝ} {μ : ProbabilityMeasure ℝ} {J : ℕ → ℝ}

theorem Compact.bounded (h : Compact S) :
    ∃ M : ℝ, 0 < M ∧ ∀ g ∈ S, ∀ x ∈ I, |g x| ≤ M := by
  by_contra! hh
  choose g hg x hx he using fun n : ℕ => hh ((n : ℝ) + 1) (by positivity)
  obtain ⟨u,f,hu,hf,ht⟩ := h g hg
  obtain ⟨z,_,hz⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr zero_le_one)
    hf.abs.continuousOn
  have ht₁ := Metric.tendstoUniformlyOn_iff.mp ht 1 zero_lt_one
  have ht₂ := (tendsto_natCast_atTop_atTop.comp hu.tendsto_atTop).eventually
    (eventually_ge_atTop |f z|)
  obtain ⟨n,hn,hn'⟩ := (ht₁.and ht₂).exists
  have hn₁ := hn _ (hx (u n))
  rw [dist_comm,Real.dist_eq,Function.comp_apply] at hn₁
  have hn₂ : |f (x (u n))| ≤ (u n : ℝ) := (hz (hx (u n))).trans hn'
  have hn₃ := abs_add_le (g (u n) (x (u n)) - f (x (u n))) (f (x (u n)))
  rw [sub_add_cancel] at hn₃
  linarith [he (u n)]

theorem bound (h : Compact S) (_hc : ∀ g ∈ S, Continuous g) :
    ∃ M : ℝ, 0 < M ∧ ∀ g ∈ S, ∀ x ∈ I, |g x| ≤ M := h.bounded

lemma moving (hc : ∀ n, Continuous (g n)) (hf : Continuous f)
    (ht : TendstoUniformlyOn g f atTop I) (hs : ∀ n, (σ n : Measure ℝ).support ⊆ I) :
    Tendsto (fun n => (∫ x, f x ∂(σ n : Measure ℝ)) - (∫ x, g n x ∂(σ n : Measure ℝ)))
      atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp ht (ε/2) (half_pos hε)] with n hn
  have hae : ∀ᵐ x ∂(σ n : Measure ℝ), x ∈ I :=
    mem_of_superset Measure.support_mem_ae (hs n)
  have hi {b : ℝ → ℝ} (hb : Continuous b) : Integrable b (σ n : Measure ℝ) := by
    have hu : IntegrableOn b I (σ n : Measure ℝ) :=
      hb.continuousOn.integrableOn_compact isCompact_Icc
    rwa [IntegrableOn,Measure.restrict_eq_self_of_ae_mem hae] at hu
  have hnorm : ∀ᵐ x ∂(σ n : Measure ℝ), ‖f x - g n x‖ ≤ ε/2 := by
    filter_upwards [hae] with x hx
    rw [← dist_eq_norm]
    exact (hn x hx).le
  rw [dist_zero_right,← integral_sub (hi hf) (hi (hc n))]
  apply lt_of_le_of_lt _ (half_lt_self hε)
  simpa only [probReal_univ,mul_one] using
    norm_integral_le_of_norm_le_const (f:=fun x => f x - g n x) hnorm

theorem convergence (h : Compact S) (hc : ∀ g ∈ S, Continuous g) (hg : ∀ n, g n ∈ S)
    (hσ : ChebPass.Rows σ J) (hlim : Tendsto σ atTop (𝓝 μ)) :
    Tendsto (fun n => (∫ x, g n x ∂(σ n : Measure ℝ)) - (∫ x, g n x ∂(μ : Measure ℝ)))
      atTop (𝓝 0) := by
  have hs : (μ : Measure ℝ).support ⊆ I := by
    rw [← hσ.limit_fixed hlim]
    exact ChebPass.lift_supp _
  refine tendsto_of_subseq_tendsto fun u hu => ?_
  obtain ⟨v,f,hv,hf,ht⟩ := h (g ∘ u) (fun n => hg (u n))
  refine ⟨v,?_⟩
  have hcg (n : ℕ) := hc _ (hg (u (v n)))
  have hw := (hσ.integral hlim f hf).comp (hu.comp hv.tendsto_atTop)
  have h₁ := moving (σ:=σ ∘ u ∘ v) hcg hf ht (fun n => hσ.supp (u (v n)))
  have h₂ := moving (σ:=fun _ => μ) hcg hf ht (fun _ => hs)
  have h₃ := (hw.sub h₁).sub ((tendsto_const_nhds (x:=∫ x, f x ∂(μ : Measure ℝ))).sub h₂)
  simpa only [Function.comp_apply,sub_sub_cancel,sub_zero,sub_self] using h₃

#print axioms Compact.bounded
#print axioms bound
#print axioms moving
#print axioms ChebFamily.convergence
end ChebFamily
