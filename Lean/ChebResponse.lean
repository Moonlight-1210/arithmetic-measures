import ChebLimit
import ChebPerturb
import ChebEnvelope

/-! Directional derivatives for continuous perturbations of the
weighted integer Chebyshev value at entire fields. -/
noncomputable section
open Real MeasureTheory Filter ChebStability
open scoped Classical Topology
namespace ChebUnit

variable {F : ℂ → ℂ} {g : ℝ → ℝ} {μ : Measure ℝ} {H : ℝ}

lemma feasible_rows {σ : ℕ → ProbabilityMeasure ℝ} {J : ℕ → ℝ}
    (h : ∀ n, Feasible (σ n : Measure ℝ) (J n)) : ChebPass.Rows σ J :=
  ⟨fun n => (h n).1,fun p hp => Eventually.of_forall fun n =>
    ⟨(h n).2.2.2 p hp,(h n).2.2.1 p hp⟩⟩

lemma perturb_limit (hF : Differentiable ℂ F) (hg : Continuous g)
    (h : Attains F μ H) {σ : ℕ → ProbabilityMeasure ℝ} {t J : ℕ → ℝ}
    (ht : Tendsto t atTop (𝓝 0)) (hσ : ∀ n, Feasible (σ n : Measure ℝ) (J n))
    (hcomp : ∀ n, objective F (σ n : Measure ℝ) (J n) + t n * (∫ x, g x ∂(σ n : Measure ℝ))
      ≤ value F + t n * (∫ x, g x ∂μ)) :
    Tendsto (fun n => ∫ x, g x ∂(σ n : Measure ℝ)) atTop (𝓝 (∫ x, g x ∂μ)) := by
  obtain ⟨M,hM,hm⟩ := ChebPerturb.bound hg
  have htop : Tendsto (fun n => value F + |t n| * (2*M)) atTop (𝓝 (value F)) := by
    simpa using (ht.abs.mul_const (2*M)).const_add (value F)
  have hu (n : ℕ) : objective F (σ n : Measure ℝ) (J n) ≤ value F + |t n| * (2*M) := by
    have ha := (abs_sub _ _).trans (add_le_add (hm μ H h.1) (hm _ _ (hσ n)))
    have hb := mul_le_mul_of_nonneg_left ha (abs_nonneg (t n))
    rw [← abs_mul] at hb
    linarith [(abs_le.mp hb).2,hcomp n]
  have hl := tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htop
    (fun n => lower hF (hσ n)) hu
  let μ' : ProbabilityMeasure ℝ := ⟨μ,h.1.2.1⟩
  exact (convergence hF (μ:=μ') h (feasible_rows hσ) hl).2.2 g hg

/-- Every continuous direction is allowed, including those for which
the perturbed field does not have an analytic extension. -/
theorem directional (hF : Differentiable ℂ F) (h : Attains F μ H) (hg : Continuous g) :
    HasDerivAt (fun t => ChebPerturb.level (ChebPerturb.perturb F g t)) (∫ x, g x ∂μ) 0 := by
  choose ν J hv he hu using fun t => ChebPerturb.compare hF hg h t
  have h₀ : ChebPerturb.level (ChebPerturb.perturb F g 0) = value F := by
    rw [show ChebPerturb.perturb F g 0 = field F from by ext; simp [ChebPerturb.perturb]]
    rfl
  refine ChebEnvelope.derivative (m:=fun t => ∫ x, g x ∂(ν t : Measure ℝ)) ?_ ?_
  · intro t
    rw [h₀]
    constructor <;> linarith [he t,hu t,lower hF (hv t)]
  intro t ht
  exact perturb_limit hF hg h (σ:=ν ∘ t) (J:=J ∘ t) ht (fun n => hv (t n))
    fun n => (he (t n)).symm.le.trans (hu (t n))

#print axioms perturb_limit
#print axioms directional
end ChebUnit
end
