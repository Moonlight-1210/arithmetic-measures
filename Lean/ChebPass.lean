import ChebUnit

/-!
Weak limits of rows satisfying each integer-polynomial test eventually,
with moving height error. Projection onto the unit interval is continuous
and preserves each row. On the compact space, lower cutoffs and weak limits
can then be taken in that order without a uniform logarithmic bound.
-/
noncomputable section
open MeasureTheory Real Filter TraceRoots Polynomial ChebUnit
open scoped Topology Classical
namespace ChebPass

structure Rows (σ : ℕ → ProbabilityMeasure ℝ) (H : ℕ → ℝ) : Prop where
  supp : ∀ n, (σ n : Measure ℝ).support ⊆ I
  tests : ∀ p : P, p ≠ 0 → ∀ᶠ n in atTop,
    (∀ᵐ x : ℝ ∂(σ n : Measure ℝ), aeval (x:ℂ) p ≠ 0) ∧
    Integrable (fun x : ℝ => log ‖aeval (x:ℂ) p‖) (σ n : Measure ℝ) ∧
    -H n * p.natDegree ≤ ∫ x : ℝ, log ‖aeval (x:ℂ) p‖ ∂(σ n : Measure ℝ)

variable {σ : ℕ → ProbabilityMeasure ℝ} {H : ℕ → ℝ} {μ : ProbabilityMeasure ℝ} {t : ℝ}

lemma Rows.subrows (h : Rows σ H) {u : ℕ → ℕ} (hu : StrictMono u) :
    Rows (σ ∘ u) (H ∘ u) where
  supp n := h.supp (u n)
  tests p hp := hu.tendsto_atTop.eventually (h.tests p hp)

def clip : ℝ → I := Set.projIcc 0 1 zero_le_one

lemma clip_cont : Continuous clip := continuous_projIcc (h:=zero_le_one)

def project (μ : ProbabilityMeasure ℝ) : ProbabilityMeasure I :=
  μ.map clip_cont.measurable.aemeasurable

def lift (ν : ProbabilityMeasure I) : ProbabilityMeasure ℝ :=
  ν.map measurable_subtype_coe.aemeasurable

lemma project_cont : Continuous project := ProbabilityMeasure.continuous_map clip_cont

lemma lift_cont : Continuous lift :=
  ProbabilityMeasure.continuous_map (continuous_subtype_val (p:=fun x : ℝ => x ∈ I))

lemma Rows.fixed (h : Rows σ H) (n : ℕ) : lift (project (σ n)) = σ n := by
  apply ProbabilityMeasure.toMeasure_injective
  rw [lift,ProbabilityMeasure.toMeasure_map,project,ProbabilityMeasure.toMeasure_map,
    Measure.map_map measurable_subtype_coe clip_cont.measurable]
  refine (Measure.map_congr (g := id) ?_).trans Measure.map_id
  have hae : ∀ᵐ x ∂(σ n : Measure ℝ), x ∈ I :=
    mem_of_superset Measure.support_mem_ae (h.supp n)
  filter_upwards [hae] with x hx
  change (clip x : ℝ) = x
  rw [clip,Set.projIcc_of_mem _ hx]

lemma Rows.limit_fixed (h : Rows σ H) (hσ : Tendsto σ atTop (𝓝 μ)) :
    lift (project μ) = μ := by
  apply tendsto_nhds_unique _ hσ
  exact (((lift_cont.comp project_cont).tendsto μ).comp hσ).congr'
    (Eventually.of_forall h.fixed)

theorem Rows.subseq (h : Rows σ H) :
    ∃ μ : ProbabilityMeasure ℝ, ∃ u : ℕ → ℕ, StrictMono u ∧
      Tendsto (σ ∘ u) atTop (𝓝 μ) := by
  obtain ⟨ν,u,hu,ht⟩ := CompactSpace.tendsto_subseq (project ∘ σ)
  exact ⟨lift ν,u,hu,((lift_cont.tendsto ν).comp ht).congr'
    (Eventually.of_forall fun n => h.fixed (u n))⟩

lemma lift_supp (ν : ProbabilityMeasure I) : (lift ν : Measure ℝ).support ⊆ I := by
  apply Measure.support_subset_of_isClosed isClosed_Icc
  rw [lift,ProbabilityMeasure.toMeasure_map]
  exact (ae_map_iff measurable_subtype_coe.aemeasurable measurableSet_Icc).mpr
    (Eventually.of_forall fun x : I => x.property)

lemma lift_integral (ν : ProbabilityMeasure I) {g : ℝ → ℝ} (hg : Continuous g) :
    (∫ x, g x ∂(lift ν : Measure ℝ)) = ∫ x : I, g x ∂(ν : Measure I) := by
  rw [lift,ProbabilityMeasure.toMeasure_map,
    integral_map measurable_subtype_coe.aemeasurable hg.aestronglyMeasurable]

theorem Rows.integral (h : Rows σ H) (hσ : Tendsto σ atTop (𝓝 μ))
    (g : ℝ → ℝ) (hg : Continuous g) :
    Tendsto (fun n => ∫ x, g x ∂(σ n : Measure ℝ)) atTop
      (𝓝 (∫ x, g x ∂(μ : Measure ℝ))) := by
  let G : C(I,ℝ) := ⟨fun x => g x,hg.comp continuous_subtype_val⟩
  have hp := (project_cont.tendsto μ).comp hσ
  have ht := ((CompactDual.cont G).tendsto (project μ)).comp hp
  rw [← h.limit_fixed hσ,lift_integral _ hg]
  refine ht.congr' (Eventually.of_forall fun n => ?_)
  change (∫ x : I, g x ∂(project (σ n) : Measure I)) = _
  rw [← lift_integral _ hg,h.fixed]

theorem Rows.cut (h : Rows σ H) (hσ : Tendsto σ atTop (𝓝 μ))
    (hH : Tendsto H atTop (𝓝 t)) {p : P} (hp : p ≠ 0) {c : ℝ} (hc : 0 < c) :
    -t * p.natDegree ≤
      ∫ x : ℝ, log (max c ‖aeval (x:ℂ) p‖) ∂(μ : Measure ℝ) := by
  let g := fun x : ℝ => log (max c ‖aeval (x:ℂ) p‖)
  have hg : Continuous g :=
    (continuous_const.max (p.continuous_aeval.comp Complex.continuous_ofReal).norm).log
      fun _ => (lt_max_of_lt_left hc).ne'
  apply le_of_tendsto_of_tendsto (hH.neg.mul_const (p.natDegree:ℝ)) (h.integral hσ g hg)
  filter_upwards [h.tests p hp] with n hn
  have hae : ∀ᵐ x ∂(σ n : Measure ℝ), x ∈ I :=
    mem_of_superset Measure.support_mem_ae (h.supp n)
  have hi : IntegrableOn g I (σ n : Measure ℝ) :=
    hg.continuousOn.integrableOn_compact isCompact_Icc
  rw [IntegrableOn,Measure.restrict_eq_self_of_ae_mem hae] at hi
  refine hn.2.2.trans (integral_mono_ae hn.2.1 hi ?_)
  exact hn.1.mono fun x hx => log_le_log (norm_pos_iff.mpr hx) (le_max_right _ _)

theorem Rows.project_tests (h : Rows σ H) (hσ : Tendsto σ atTop (𝓝 μ))
    (hH : Tendsto H atTop (𝓝 t)) : ChebDual.Tests (project μ) t := by
  intro p hp
  have hg : Continuous (fun x : I => aeval (x:ℂ) p) :=
    (p.continuous_aeval.comp Complex.continuous_ofReal).comp continuous_subtype_val
  have hcut (n : ℕ) :
      0 ≤ ∫ x : I, log (max (exp (-(n:ℝ) - t*p.natDegree)) ‖aeval (x:ℂ) p‖) +
        t*p.natDegree ∂(project μ : Measure I) := by
    let c := exp (-(n:ℝ) - t*p.natDegree)
    have hc : 0 < c := exp_pos _
    have hg₁ : Continuous (fun x : ℝ => log (max c ‖aeval (x:ℂ) p‖)) :=
      (continuous_const.max (p.continuous_aeval.comp Complex.continuous_ofReal).norm).log
        fun _ => (lt_max_of_lt_left hc).ne'
    have hi : Integrable (fun x : I => log (max c ‖aeval (x:ℂ) p‖))
        (project μ : Measure I) :=
      (hg₁.comp continuous_subtype_val).integrable_of_hasCompactSupport (.of_compactSpace _)
    rw [integral_add hi (integrable_const _),integral_const,probReal_univ,one_smul,
      ← lift_integral _ hg₁,h.limit_fixed hσ]
    linarith [h.cut hσ hH hp hc]
  obtain ⟨hz,hi,hl⟩ := CompactLog.shifted (μ := (project μ : Measure I)) hg.norm
    (fun _ => norm_nonneg _) (t*p.natDegree) hcut
  exact ⟨hz.mono (fun _ hx => norm_pos_iff.mp hx),hi,by rwa [neg_mul]⟩

theorem Rows.feasible (h : Rows σ H) (hσ : Tendsto σ atTop (𝓝 μ))
    (hH : Tendsto H atTop (𝓝 t)) : Feasible (μ : Measure ℝ) t := by
  rw [← h.limit_fixed hσ]
  refine ⟨lift_supp _,?_⟩
  rw [lift,ProbabilityMeasure.toMeasure_map]
  exact ChebCertificate.push (h.project_tests hσ hH)

#print axioms Rows.subrows
#print axioms Rows.subseq
#print axioms Rows.integral
#print axioms Rows.feasible

end ChebPass
