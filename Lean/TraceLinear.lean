import TraceEventual
import TraceAttainDual

/-!
Recover the original measures from their projections onto the fixed
compact trace interval. The approximation error is controlled uniformly
for a given linear growth bound by the first moment of the discarded tail.
-/
noncomputable section
open Real Filter MeasureTheory Set TraceEventual TraceNormalize TraceAttainDual TraceTail
open scoped Topology Classical
namespace TraceLinear

def clip (x : ℝ) : TraceAttainDual.X :=
  Set.projIcc 0 TraceTail.cutoff TraceTail.cutoff_pos.le x

lemma clip_cont : Continuous clip := continuous_projIcc (h:=TraceTail.cutoff_pos.le)

def project (μ : ProbabilityMeasure ℝ) : ProbabilityMeasure TraceAttainDual.X :=
  μ.map clip_cont.measurable.aemeasurable

def lift (ν : ProbabilityMeasure TraceAttainDual.X) : ProbabilityMeasure ℝ :=
  ν.map measurable_subtype_coe.aemeasurable

lemma clip_le {x : ℝ} (hx : 0 ≤ x) : (clip x : ℝ) ≤ x :=
  max_le hx (min_le_right _ _)

lemma clip_eq {x : ℝ} (hx : x ∈ X) : (clip x : ℝ) = x := by
  rw [clip,projIcc_of_mem _ hx]

variable {μ : ℕ → ProbabilityMeasure ℝ} {ν : ProbabilityMeasure X}

lemma integrable (h : Rows μ) (n : ℕ) (g : ℝ → ℝ) (hg : Continuous g)
    (hC : ∃ C : ℝ, ∀ x : ℝ, 0 ≤ x → |g x| ≤ C*(1+x)) :
    Integrable g (μ n : Measure ℝ) := by
  obtain ⟨C,hC⟩ := hC
  apply (((integrable_const (1:ℝ)).add (h.first n)).const_mul C).mono' hg.aestronglyMeasurable
  filter_upwards [h.nn n] with x hx
  exact (Real.norm_eq_abs _).le.trans (hC x hx)

lemma constant_nonneg {g : ℝ → ℝ} {C : ℝ}
    (hC : ∀ x : ℝ, 0 ≤ x → |g x| ≤ C*(1+x)) : 0 ≤ C := by
  simpa using (abs_nonneg _).trans (hC 0 le_rfl)

lemma clipped_bound {g : ℝ → ℝ} {C : ℝ}
    (hC : ∀ x : ℝ, 0 ≤ x → |g x| ≤ C*(1+x)) {x : ℝ} (hx : 0 ≤ x) :
    |g (clip x)| ≤ C*(1+x) :=
  (hC _ (clip x).property.1).trans
    (mul_le_mul_of_nonneg_left (by linarith [clip_le hx]) (constant_nonneg hC))

lemma difference {g : ℝ → ℝ} {C : ℝ}
    (hC : ∀ x : ℝ, 0 ≤ x → |g x| ≤ C*(1+x)) {x : ℝ} (hx : 0 ≤ x) :
    ‖g x - g (clip x)‖ ≤ (4*C)*((Ioi cutoff).indicator (fun t : ℝ => t) x) := by
  rcases le_or_gt x cutoff with h₁ | h₁
  · rw [indicator_of_notMem (show x ∉ Ioi cutoff from not_lt.mpr h₁),clip_eq ⟨hx,h₁⟩]
    simp
  rw [indicator_of_mem (show x ∈ Ioi cutoff from h₁),Real.norm_eq_abs]
  have hh : 1 ≤ x := by linarith [eight_le_cutoff]
  have hv := mul_le_mul_of_nonneg_left hh (constant_nonneg hC)
  linarith [abs_sub (g x) (g (clip x)),hC x hx,clipped_bound hC hx]

lemma error (h : Rows μ) (n : ℕ) (g : ℝ → ℝ) (hg : Continuous g) {C : ℝ}
    (hC : ∀ x : ℝ, 0 ≤ x → |g x| ≤ C*(1+x)) :
    ‖(∫ x, g x ∂(μ n : Measure ℝ)) - (∫ x : ℝ, g (clip x) ∂(μ n : Measure ℝ))‖ ≤
      (4*C)*(∫ x : ℝ in Ioi cutoff, x ∂(μ n : Measure ℝ)) := by
  have hc : Continuous (fun x : ℝ => g (clip x)) :=
    hg.comp (continuous_subtype_val.comp clip_cont)
  have hi := integrable h n _ hc ⟨C,fun _ hx => clipped_bound hC hx⟩
  rw [← integral_sub (integrable h n g hg ⟨C,hC⟩) hi,← integral_indicator measurableSet_Ioi,
    ← integral_const_mul]
  apply norm_integral_le_of_norm_le (((h.first n).indicator measurableSet_Ioi).const_mul (4*C))
  filter_upwards [h.nn n] with x hx
  exact difference hC hx

lemma clipped_limit (hp : Tendsto (fun n => project (μ n)) atTop (𝓝 ν))
    (g : ℝ → ℝ) (hg : Continuous g) :
    Tendsto (fun n => ∫ x : ℝ, g (clip x) ∂(μ n : Measure ℝ)) atTop
      (𝓝 (∫ x, g x ∂(lift ν : Measure ℝ))) := by
  let G : C(X,ℝ) := ⟨fun x => g x,hg.comp continuous_subtype_val⟩
  have he := ((CompactDual.cont G).tendsto ν).comp hp
  have he' : ∀ ρ : ProbabilityMeasure ℝ,
      CompactDual.expect G (project ρ) = ∫ x : ℝ, g (clip x) ∂(ρ : Measure ℝ) := by
    intro ρ
    rw [CompactDual.expect,project,ProbabilityMeasure.toMeasure_map,
      integral_map clip_cont.measurable.aemeasurable G.continuous.aestronglyMeasurable]
    rfl
  rw [lift,ProbabilityMeasure.toMeasure_map,
    integral_map measurable_subtype_coe.aemeasurable hg.aestronglyMeasurable]
  exact he.congr' (Eventually.of_forall fun n => he' (μ n))

theorem linear (h : Rows μ)
    (ht : Tendsto (fun n => TraceRate.mean (μ n : Measure ℝ)) atTop (𝓝 dualValue))
    (hp : Tendsto (fun n => project (μ n)) atTop (𝓝 ν))
    (g : ℝ → ℝ) (hg : Continuous g)
    (hC : ∃ C : ℝ, ∀ x : ℝ, 0 ≤ x → |g x| ≤ C*(1+x)) :
    Tendsto (fun n => ∫ x, g x ∂(μ n : Measure ℝ)) atTop
      (𝓝 (∫ x, g x ∂(lift ν : Measure ℝ))) := by
  obtain ⟨C,hC⟩ := hC
  have he : Tendsto (fun n => (∫ x, g x ∂(μ n : Measure ℝ)) -
      (∫ x : ℝ, g (clip x) ∂(μ n : Measure ℝ))) atTop (𝓝 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simp only [sub_zero]
    apply squeeze_zero (fun _ => norm_nonneg _) (fun n => error h n g hg hC)
    simpa only [mul_zero] using (h.tail ht).const_mul (4*C)
  simpa only [sub_add_cancel,zero_add] using he.add (clipped_limit hp g hg)

theorem weak (h : Rows μ)
    (ht : Tendsto (fun n => TraceRate.mean (μ n : Measure ℝ)) atTop (𝓝 dualValue))
    (hp : Tendsto (fun n => project (μ n)) atTop (𝓝 ν)) :
    Tendsto μ atTop (𝓝 (lift ν)) := by
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro g
  apply linear h ht hp g g.continuous
  refine ⟨‖g‖,fun x hx => ?_⟩
  rw [← Real.norm_eq_abs]
  exact (g.norm_coe_le_norm x).trans
    (le_mul_of_one_le_right (norm_nonneg _) (le_add_of_nonneg_right hx))

#print axioms integrable
#print axioms error
#print axioms linear
#print axioms weak
end TraceLinear
end
