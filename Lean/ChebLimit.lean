import ChebRigidity
import ChebPass
import ChebEmpirical

/-!
Weak convergence, including the original unsmoothed real conjugate
measures. Each fixed integer polynomial test need hold only eventually.
No separate limit hypothesis on the allowances is needed.
-/
noncomputable section
open Real Filter MeasureTheory TraceNormalize TraceRoots ChebStability ChebPass
open scoped Classical Topology

namespace ChebUnit
variable {F : ℂ → ℂ} {σ : ℕ → ProbabilityMeasure ℝ} {H : ℕ → ℝ}
  {μ ν : ProbabilityMeasure ℝ} {J : ℝ}

lemma limit_height (hF : Differentiable ℂ F) (h : Rows σ H)
    (ht : Tendsto (fun n => objective F (σ n : Measure ℝ) (H n)) atTop (𝓝 (value F)))
    (hσ : Tendsto σ atTop (𝓝 ν)) :
    Tendsto H atTop (𝓝 (value F - ∫ x, field F x ∂(ν : Measure ℝ))) ∧
    Attains F (ν : Measure ℝ) (value F - ∫ x, field F x ∂(ν : Measure ℝ)) := by
  have hH := ht.sub (h.integral hσ (field F) (continuous_field hF))
  simp only [objective,add_sub_cancel_left] at hH
  exact ⟨hH,h.feasible hσ hH,by unfold objective; ring⟩

theorem convergence (hF : Differentiable ℂ F) (hμ : Attains F (μ : Measure ℝ) J)
    (h : Rows σ H)
    (ht : Tendsto (fun n => objective F (σ n : Measure ℝ) (H n)) atTop (𝓝 (value F))) :
    Tendsto σ atTop (𝓝 μ) ∧ Tendsto H atTop (𝓝 J) ∧
    ∀ g : ℝ → ℝ, Continuous g →
      Tendsto (fun n => ∫ x, g x ∂(σ n : Measure ℝ)) atTop (𝓝 (∫ x, g x ∂(μ : Measure ℝ))) := by
  have hw : Tendsto σ atTop (𝓝 μ) := by
    refine tendsto_of_subseq_tendsto fun u hu => ?_
    have hr : Rows (σ ∘ u) (H ∘ u) :=
      ⟨fun n => h.supp (u n),fun p hp => hu.eventually (h.tests p hp)⟩
    obtain ⟨ν,v,hv,hν⟩ := hr.subseq
    have he := (limit_height hF (hr.subrows hv) (ht.comp (hu.comp hv.tendsto_atTop)) hν).2
    have heq := ProbabilityMeasure.toMeasure_injective (unique hF he hμ).1
    exact ⟨v,heq ▸ hν⟩
  obtain ⟨hH,he⟩ := limit_height hF h ht hw
  rw [(unique hF he hμ).2] at hH
  exact ⟨hw,hH,h.integral hw⟩

lemma attaining_probability (hF : Differentiable ℂ F) :
    ∃ (μ : ProbabilityMeasure ℝ) (H : ℝ), Attains F (μ : Measure ℝ) H := by
  obtain ⟨μ,H,h⟩ := (minimum hF).2
  exact ⟨⟨μ,h.1.2.1⟩,H,h⟩

def height (p : P) := logLead p / p.natDegree

def orbitValue (F : ℂ → ℂ) (p : P) :=
  (((p.aroots ℂ).map fun z => field F z.re).sum + logLead p) / p.natDegree

lemma orbit_objective (F : ℂ → ℂ) {R : P} (hR : Factor R) :
    objective F (ChebEmpirical.law R hR : Measure ℝ) (height R) = orbitValue F R := by
  rw [objective,ChebEmpirical.law_integral hR,height,orbitValue,add_div]

variable {R : ℕ → P}
def InUnit (R : P) := ∀ z ∈ R.aroots ℂ, z = (z.re:ℂ) ∧ z.re ∈ I

/-- This is a conditional assertion about every sequence meeting the
displayed numerical limit. It does not supply the sequence. -/
theorem conjugates (hF : Differentiable ℂ F) (hμ : Attains F (μ : Measure ℝ) J)
    (hR : ∀ n, Factor (R n)) (hall : ∀ n, InUnit (R n)) (hinj : Function.Injective R)
    (ht : Tendsto (fun n => orbitValue F (R n)) atTop (𝓝 (value F))) :
    Tendsto (fun n => ChebEmpirical.law (R n) (hR n)) atTop (𝓝 μ) ∧
    Tendsto (fun n => height (R n)) atTop (𝓝 J) ∧ ∀ g : ℝ → ℝ, Continuous g →
      Tendsto (fun n => ∫ x, g x ∂(ChebEmpirical.law (R n) (hR n) : Measure ℝ)) atTop
        (𝓝 (∫ x, g x ∂(μ : Measure ℝ))) := by
  have hr : Rows (fun n => ChebEmpirical.law (R n) (hR n)) (fun n => height (R n)) :=
    ⟨fun n => ChebEmpirical.support (hR n) (hall n),ChebEmpirical.tests hR hall hinj⟩
  exact convergence hF hμ hr (ht.congr' (Eventually.of_forall fun n =>
    (orbit_objective F (hR n)).symm))

theorem unit_conjugates :
    ∃ μ : ProbabilityMeasure ℝ, Feasible (μ : Measure ℝ) (ChebValue.value I) ∧
      ∀ (R : ℕ → P) (hR : ∀ n, Factor (R n)), (∀ n, InUnit (R n)) →
        Function.Injective R → Tendsto (fun n => height (R n)) atTop (𝓝 (ChebValue.value I)) →
        Tendsto (fun n => ChebEmpirical.law (R n) (hR n)) atTop (𝓝 μ) := by
  obtain ⟨ρ,hρ,_⟩ := unweighted
  let ρ' : ProbabilityMeasure ℝ := ⟨ρ,hρ.2.1⟩
  refine ⟨ρ',hρ,?_⟩
  intro R hR hall hinj ht
  have hF : Differentiable ℂ (fun _ : ℂ => (0:ℂ)) := differentiable_const _
  have hμ : Attains (fun _ => 0) (ρ' : Measure ℝ) (ChebValue.value I) :=
    ⟨hρ,by simp [objective,field,value_zero]⟩
  apply (conjugates hF hμ hR hall hinj _).1
  rw [value_zero]
  exact ht.congr' (Eventually.of_forall fun n => by simp [height,orbitValue,field])

#print axioms convergence
#print axioms conjugates
#print axioms unit_conjugates
end ChebUnit
end
