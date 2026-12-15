import TraceLimitTests
import TraceLinear
import SmithEnergyGlobal

/-!
Linear-growth equidistribution from eventual tests. No uniform bound on
the roots and no arithmeticity assumption on an individual row.
-/
noncomputable section
open MeasureTheory Real Filter TraceNormalize TraceRoots TraceRate TraceEventual
  TraceConsequences TraceLinear TraceAttainDual TraceEmpirical
open scoped Topology Classical
namespace TraceLimit

def base : ProbabilityMeasure X := simultaneous.choose
def optimal : ProbabilityMeasure ℝ := lift base

lemma property : admissible (optimal : Measure ℝ) ∧
    mean (optimal : Measure ℝ) ≤ dualValue :=
  TraceAttainment.push base simultaneous.choose_spec.1 simultaneous.choose_spec.2

theorem mean_eq : mean (optimal : Measure ℝ) = dualValue :=
  le_antisymm property.2 (weak_dual property.1)

theorem identify {ν : Measure ℝ} (ha : admissible ν) (hv : mean ν ≤ dualValue) :
    ν = (optimal : Measure ℝ) ∧ TraceEmbedding.energy ν = 0 ∧
    IsCompact ν.support ∧ ν.support ⊆ Set.Ioc 0 TraceTail.cutoff := by
  obtain ⟨η,_,_,he,hk,hs,hu⟩ := TraceAttainment.unique_minimum
  have ha' := (hu ν ha).2.mp (le_antisymm hv (weak_dual ha))
  have ho := (hu _ property.1).2.mp mean_eq
  exact ⟨ha'.trans ho.symm,ha'.symm ▸ he,ha'.symm ▸ hk,ha'.symm ▸ hs⟩

lemma project_lift (ν : ProbabilityMeasure X) : project (lift ν) = ν := by
  apply ProbabilityMeasure.toMeasure_injective
  rw [project,ProbabilityMeasure.toMeasure_map,lift,ProbabilityMeasure.toMeasure_map,
    Measure.map_map clip_cont.measurable measurable_subtype_coe]
  have h : (TraceLinear.clip ∘ (Subtype.val : X → ℝ)) = id := by
    ext x
    exact clip_eq x.property
  rw [h,Measure.map_id]

variable {μ : ℕ → ProbabilityMeasure ℝ} {ν : ProbabilityMeasure X}

lemma pass_test (h : Rows μ)
    (ht : Tendsto (fun n => mean (μ n : Measure ℝ)) atTop (𝓝 dualValue))
    (hp : Tendsto (fun n => project (μ n)) atTop (𝓝 ν)) (i : J) :
    0 ≤ CompactDual.expect (f i) ν := by
  let g := test i.1.val i.2
  have hc : Continuous g := cont _ _
  have hb := growth i.1.val i.1.property i.2
  have hi : 0 ≤ ∫ x, g x ∂(lift ν : Measure ℝ) := by
    apply ge_of_tendsto (linear h ht hp g hc hb)
    filter_upwards [h.tests _ i.1.property] with n hn
    refine hn.2.2.trans (integral_mono_ae hn.2.1 (TraceLinear.integrable h n g hc hb) ?_)
    filter_upwards [hn.1] with x hx
    exact log_le_log (norm_pos_iff.mpr hx) (le_max_right _ _)
  rw [lift,ProbabilityMeasure.toMeasure_map,
    integral_map measurable_subtype_coe.aemeasurable hc.aestronglyMeasurable] at hi
  exact hi

theorem limit_eq (h : Rows μ)
    (ht : Tendsto (fun n => mean (μ n : Measure ℝ)) atTop (𝓝 dualValue))
    (hp : Tendsto (fun n => project (μ n)) atTop (𝓝 ν)) :
    ν = base := by
  have hv : mean (lift ν : Measure ℝ) = dualValue := by
    refine tendsto_nhds_unique (linear h ht hp (fun x => x) continuous_id ?_) ht
    exact ⟨1,fun x hx => by rw [abs_of_nonneg hx,one_mul]; linarith⟩
  have hF : 0 ≤ CompactDual.expect F ν := by
    have hint : Integrable (fun x : X => (x:ℝ)) (ν : Measure X) :=
      continuous_subtype_val.integrable_of_hasCompactSupport (.of_compactSpace _)
    rw [mean,lift,ProbabilityMeasure.toMeasure_map,
      integral_map (f:=fun x : ℝ => x) measurable_subtype_coe.aemeasurable
        measurable_id.aestronglyMeasurable] at hv
    change 0 ≤ ∫ x : X, dualValue - (x:ℝ) ∂(ν : Measure X)
    rw [integral_sub (integrable_const dualValue) hint,integral_const,probReal_univ,one_smul]
    exact sub_nonneg.mpr hv.le
  have ha := TraceAttainment.push ν hF (pass_test h ht hp)
  have he : lift ν = lift base :=
    ProbabilityMeasure.toMeasure_injective (identify ha.1 ha.2).1
  exact (project_lift ν).symm.trans ((congrArg project he).trans (project_lift base))

theorem projected (h : Rows μ)
    (ht : Tendsto (fun n => mean (μ n : Measure ℝ)) atTop (𝓝 dualValue)) :
    Tendsto (fun n => project (μ n)) atTop (𝓝 base) := by
  apply tendsto_nhds_of_unique_mapClusterPt
  intro ν hν
  obtain ⟨u,hu,hp⟩ := hν.tendsto_subseq
  exact limit_eq (subrows h hu) (ht.comp hu.tendsto_atTop) hp

def Converges (σ : ℕ → ProbabilityMeasure ℝ) : Prop :=
  Tendsto σ atTop (𝓝 optimal) ∧ ∀ g : ℝ → ℝ, Continuous g →
    (∃ C : ℝ, ∀ x : ℝ, 0 ≤ x → |g x| ≤ C*(1+x)) →
    Tendsto (fun n => ∫ x, g x ∂(σ n : Measure ℝ)) atTop
      (𝓝 (∫ x, g x ∂(optimal : Measure ℝ)))

theorem convergence (h : Rows μ)
    (ht : Tendsto (fun n => mean (μ n : Measure ℝ)) atTop (𝓝 dualValue)) :
    Converges μ :=
  ⟨weak h ht (projected h ht),linear h ht (projected h ht)⟩

theorem arithmetic (h : ∀ n, admissible (μ n : Measure ℝ))
    (ht : Tendsto (fun n => mean (μ n : Measure ℝ)) atTop (𝓝 dualValue)) :
    Converges μ :=
  convergence ⟨fun n => (h n).2.1.nonnegative,fun n => (h n).2.1.first,
    fun p hp => Eventually.of_forall fun n =>
      ⟨(h n).2.2 p hp,(h n).2.1.finite p hp,(h n).2.1.lower p hp⟩⟩ ht

theorem empirical {R : ℕ → P} (hR : ∀ n, TraceExceptions.Target (R n))
    (hinj : Function.Injective R)
    (ht : Tendsto (fun n => TraceExceptions.mean (R n)) atTop (𝓝 dualValue)) :
    Converges (fun n => law (R n) (hR n)) := by
  refine convergence (rows hR hinj) ?_
  simpa only [TraceEmpirical.mean_eq] using
    (show Tendsto (fun n => mean (law (R n) (hR n) : Measure ℝ)) atTop (𝓝 dualValue) by
      simp_rw [TraceEmpirical.mean_eq]; exact ht)

#print axioms identify
#print axioms pass_test
#print axioms projected
#print axioms convergence
#print axioms arithmetic
#print axioms empirical
end TraceLimit
