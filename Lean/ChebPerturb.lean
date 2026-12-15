import ChebRigidity

/-!
The integer Chebyshev threshold for continuous perturbations on [0,1].
The perturbed minimizers need no differentiability assumption on the direction.
-/
noncomputable section
open Real MeasureTheory Filter Polynomial ChebUnit ChebStability
open scoped Classical

namespace ChebPerturb

def level (f : ℝ → ℝ) := sInf (ChebMain.levels I f)

def perturb (F : ℂ → ℂ) (g : ℝ → ℝ) (t x : ℝ) := field F x + t * g x

variable {F : ℂ → ℂ} {f g : ℝ → ℝ} {μ : Measure ℝ} {H b : ℝ}

lemma integrable (hg : Continuous g) (h : Feasible μ H) : Integrable g μ := by
  have := h.2.1
  have hi : IntegrableOn g I μ := hg.continuousOn.integrableOn_compact isCompact_Icc
  rwa [IntegrableOn,Measure.restrict_eq_self_of_ae_mem h.ae] at hi

theorem bound (hg : Continuous g) : ∃ M : ℝ, 0 < M ∧
    ∀ (ν : Measure ℝ) (J : ℝ), Feasible ν J → |∫ x, g x ∂ν| ≤ M := by
  obtain ⟨z,_,hz⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr zero_le_one)
    hg.abs.continuousOn
  refine ⟨|g z|+1,by positivity,?_⟩
  intro ν J hv
  have := hv.2.1
  have h : ∀ᵐ x ∂ν, ‖g x‖ ≤ |g z| + 1 := by
    filter_upwards [hv.ae] with x hx
    rw [Real.norm_eq_abs]
    exact (hz hx).trans (le_add_of_nonneg_right zero_le_one)
  simpa only [Real.norm_eq_abs,probReal_univ,mul_one] using
    norm_integral_le_of_norm_le_const (f:=g) h

theorem minimum (hf : Continuous f) :
    IsLeast (ChebMain.levels I f) (level f) ∧
    ∃ (ν : ProbabilityMeasure ℝ) (J : ℝ), Feasible (ν : Measure ℝ) J ∧
      level f = (∫ x, f x ∂(ν : Measure ℝ)) + J := by
  obtain ⟨ρ,J,_,ht,hmin,_⟩ := ChebMain.unit_minimum hf
  have he : level f = J + ChebWeighted.avg ρ f := hmin.csInf_eq
  let ν : ProbabilityMeasure ℝ := ⟨(ρ : Measure I).map Subtype.val,(ChebCertificate.push ht).1⟩
  refine ⟨he.symm ▸ hmin,ν,J,⟨?_,ChebCertificate.push ht⟩,?_⟩
  · change ((ρ : Measure I).map Subtype.val).support ⊆ I
    apply Measure.support_subset_of_isClosed isClosed_Icc
    exact (ae_map_iff measurable_subtype_coe.aemeasurable measurableSet_Icc).mpr
      (Eventually.of_forall fun x : I => x.property)
  change level f = (∫ x, f x ∂(ρ : Measure I).map Subtype.val) + J
  rw [integral_map measurable_subtype_coe.aemeasurable hf.measurable.aestronglyMeasurable,add_comm]
  exact he

lemma below (hf : Continuous f) (hb : b < level f) :
    ∃ p : TraceRoots.P, p ≠ 0 ∧ 0 < p.natDegree ∧
      ∀ x ∈ I, ‖aeval (x:ℂ) p‖ ≤ exp ((f x - b)*p.natDegree) := by
  have h : ¬ ChebWeighted.Lower I (fun x => b - f x) :=
    fun hh => hb.not_ge ((ChebPerturb.minimum hf).1.2 (show b ∈ ChebMain.levels I f from hh))
  unfold ChebWeighted.Lower at h
  push Not at h
  obtain ⟨p,hp,hu⟩ := h
  have hlt (x) (hx : x ∈ I) : ‖aeval (x:ℂ) p‖ < exp ((f x - b)*p.natDegree) := by
    have hh := hu x hx
    rw [ChebWeighted.normAt] at hh
    rw [← neg_sub b,neg_mul,exp_neg,inv_eq_one_div,lt_div_iff₀ (exp_pos _),mul_comm]
    exact hh
  have hd : 0 < p.natDegree := by
    obtain ⟨x,hx,hup⟩ := ChebValue.feasible zero_lt_one p hp
    have hlow := hlt x hx
    by_contra! hh
    simp only [Nat.eq_zero_of_le_zero hh,Nat.cast_zero,mul_zero] at hup hlow
    exact hlow.not_ge hup
  exact ⟨p,hp,hd,fun x hx => (hlt x hx).le⟩

theorem lower (hf : Continuous f) (ht : Feasible μ H) :
    level f ≤ (∫ x, f x ∂μ) + H := by
  have := ht.2.1
  by_contra! hh
  obtain ⟨b,hb,hb'⟩ := exists_between hh
  obtain ⟨p,hp,hd,hu⟩ := ChebPerturb.below hf hb'
  have hi := ((integrable hf ht).sub (integrable_const b)).mul_const (p.natDegree:ℝ)
  obtain ⟨hp₁,hp₂⟩ := ht.2.2.1 p hp
  have hle : (fun x : ℝ => log ‖aeval (x:ℂ) p‖) ≤ᵐ[μ]
      (fun x => (f x - b) * p.natDegree) := by
    filter_upwards [ht.ae,ht.2.2.2 p hp] with x hx hn
    exact (log_le_iff_le_exp (norm_pos_iff.mpr hn)).mpr (hu x hx)
  have hv := hp₂.trans (integral_mono_ae hp₁ hi hle)
  simp only [Pi.sub_apply] at hv
  rw [integral_mul_const,integral_sub (integrable hf ht) (integrable_const _),
    integral_const,probReal_univ,one_smul] at hv
  have hv' := le_of_mul_le_mul_right hv (Nat.cast_pos.mpr hd)
  linarith

lemma integral_perturb (hF : Differentiable ℂ F) (hg : Continuous g) (h : Feasible μ H) (t : ℝ) :
    (∫ x, perturb F g t x ∂μ) + H = objective F μ H + t * (∫ x, g x ∂μ) := by
  unfold perturb objective
  rw [integral_add (h.integrable hF) ((integrable hg h).const_mul t),integral_const_mul]
  ring

theorem compare (hF : Differentiable ℂ F) (hg : Continuous g) (h : Attains F μ H) (t : ℝ) :
    ∃ (ν : ProbabilityMeasure ℝ) (J : ℝ), Feasible (ν : Measure ℝ) J ∧
      level (perturb F g t) = objective F (ν : Measure ℝ) J + t * (∫ x, g x ∂(ν : Measure ℝ)) ∧
      level (perturb F g t) ≤ value F + t * (∫ x, g x ∂μ) := by
  have hf : Continuous (perturb F g t) := (continuous_field hF).add (continuous_const.mul hg)
  obtain ⟨ν,J,hν,he⟩ := (ChebPerturb.minimum hf).2
  refine ⟨ν,J,hν,he.trans (integral_perturb hF hg hν t),?_⟩
  have hu := ChebPerturb.lower hf h.1
  rwa [integral_perturb hF hg h.1 t,h.2] at hu

#print axioms bound
#print axioms ChebPerturb.minimum
#print axioms ChebPerturb.lower
#print axioms compare
end ChebPerturb
