import ChebFamily
import ChebLipschitz

/-!
Uniform first variation over families compact on the support. Specializing
to bounded Lipschitz directions gives a Fréchet estimate on the unit interval.
-/
noncomputable section
open MeasureTheory Filter ChebStability ChebPerturb
open scoped Classical Topology
namespace ChebUnit

variable {F : ℂ → ℂ} {μ : Measure ℝ} {H : ℝ} {S : Set (ℝ → ℝ)}

lemma avg_bound {g : ℝ → ℝ} {M : ℝ} (h : Feasible μ H)
    (hM : ∀ x ∈ I, |g x| ≤ M) : |∫ x, g x ∂μ| ≤ M := by
  have := h.2.1
  have hb : ∀ᵐ x ∂μ, ‖g x‖ ≤ M := h.ae.mono fun x hx => by
    rw [Real.norm_eq_abs]
    exact hM x hx
  simpa only [Real.norm_eq_abs,probReal_univ,mul_one] using
    norm_integral_le_of_norm_le_const (f:=g) hb

/-- The direction may change at every step. The family is required to
be relatively compact only on the interval of the problem. -/
theorem uniform_variation (hF : Differentiable ℂ F) (h : Attains F μ H)
    (hs : ChebFamily.Compact S) (hc : ∀ g ∈ S, Continuous g)
    {g : ℕ → ℝ → ℝ} (hg : ∀ n, g n ∈ S) {t : ℕ → ℝ} (ht : Tendsto t atTop (𝓝 0)) :
    Tendsto (fun n => |t n|⁻¹ * |level (perturb F (g n) (t n)) - value F -
      t n * (∫ x, g n x ∂μ)|) atTop (𝓝 0) := by
  obtain ⟨M,hM,hm⟩ := ChebFamily.bound hs hc
  choose ν J hv he hu using fun n => ChebPerturb.compare hF (hc _ (hg n)) h (t n)
  let a := fun n => ∫ x, g n x ∂μ
  let b := fun n => ∫ x, g n x ∂(ν n : Measure ℝ)
  have htop : Tendsto (fun n => value F + |t n| * (2*M)) atTop (𝓝 (value F)) := by
    simpa using (ht.abs.mul_const (2*M)).const_add (value F)
  have h₁ (n : ℕ) : objective F (ν n : Measure ℝ) (J n) ≤ value F + |t n| * (2*M) := by
    have hba : |a n - b n| ≤ M+M := (abs_sub _ _).trans (add_le_add
      (avg_bound h.1 (hm _ (hg n))) (avg_bound (hv n) (hm _ (hg n))))
    have hb := mul_le_mul_of_nonneg_left hba (abs_nonneg (t n))
    rw [← abs_mul] at hb
    have hu' : objective F (ν n : Measure ℝ) (J n) + t n * b n ≤ value F + t n * a n :=
      (he n).symm.le.trans (hu n)
    linarith [(abs_le.mp hb).2]
  have hl := tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htop
    (fun n => ChebUnit.lower hF (hv n)) h₁
  let μ' : ProbabilityMeasure ℝ := ⟨μ,h.1.2.1⟩
  have hw := (convergence hF (μ:=μ') h (feasible_rows hv) hl).1
  have hlim : Tendsto (fun n => |b n-a n|) atTop (𝓝 0) := by
    simpa only [abs_zero,a,b,μ',ProbabilityMeasure.coe_mk] using (ChebFamily.convergence hs hc hg (feasible_rows hv) hw).abs
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun _ => by positivity) ?_
  intro n
  change |t n|⁻¹ * |level (perturb F (g n) (t n)) - value F - t n * a n| ≤ |b n-a n|
  have hupper : level (perturb F (g n) (t n)) ≤ value F + t n * a n := hu n
  have hlower : value F + t n * b n ≤ level (perturb F (g n) (t n)) :=
    (add_le_add_left (ChebUnit.lower hF (hv n)) _).trans_eq (he n).symm
  by_cases hzero : t n = 0
  · rw [hzero,abs_zero,inv_zero,zero_mul]
    exact abs_nonneg _
  rw [inv_mul_le_iff₀ (abs_pos.mpr hzero),← abs_mul]
  exact abs_le.mpr ⟨by linarith [neg_le_abs (t n*(b n-a n))],
    by linarith [abs_nonneg (t n*(b n-a n))]⟩

theorem lipschitz_variation (hF : Differentiable ℂ F) (h : Attains F μ H)
    {g : ℕ → ℝ → ℝ} (hg : ∀ n, g n ∈ ChebLipschitz.ball)
    {t : ℕ → ℝ} (ht : Tendsto t atTop (𝓝 0)) :
    Tendsto (fun n => |t n|⁻¹ * |level (perturb F (g n) (t n)) - value F -
      t n * (∫ x, g n x ∂μ)|) atTop (𝓝 0) :=
  uniform_variation hF h ChebLipschitz.compact (fun _ hv => hv.1.continuous) hg ht


variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Fréchet differentiability along any linear parametrization whose
unit ball is relatively compact in the uniform norm on [0,1].
The differential is integration of the perturbation against the minimizer. -/
theorem frechet (hF : Differentiable ℂ F) (h : Attains F μ H)
    (T : E →ₗ[ℝ] (ℝ → ℝ)) (hc : ∀ v, Continuous (T v))
    (hs : ChebFamily.Compact (T '' Metric.closedBall 0 1)) :
    ∃ L : E →L[ℝ] ℝ, (∀ v, L v = ∫ x, T v x ∂μ) ∧
    HasFDerivAt (fun v => level (field F + T v)) L 0 := by
  let l : E →ₗ[ℝ] ℝ := {
    toFun := fun v => ∫ x, T v x ∂μ
    map_add' := fun v w => by
      rw [map_add]
      exact integral_add (ChebPerturb.integrable (hc v) h.1) (ChebPerturb.integrable (hc w) h.1)
    map_smul' := fun r v => by
      rw [map_smul]
      exact integral_const_mul _ _ }
  let u := fun v : E => ‖v‖⁻¹ • v
  have hu (v : E) : T (u v) ∈ T '' Metric.closedBall 0 1 := by
    refine ⟨u v,?_,rfl⟩
    rw [Metric.mem_closedBall,dist_zero_right]
    unfold u
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    exact inv_mul_le_one_of_le₀ le_rfl (norm_nonneg v)
  have hv (v : E) : ‖v‖ • u v = v := by
    by_cases hz : v = 0
    · simp [hz]
    rw [show u v = ‖v‖⁻¹ • v from rfl,smul_smul,mul_inv_cancel₀ (norm_ne_zero_iff.mpr hz),one_smul]
  have hi (v : E) : l v = ‖v‖ * ∫ x, T (u v) x ∂μ := by
    calc
      l v = l (‖v‖ • u v) := by rw [hv]
      _ = _ := by rw [map_smul]; rfl
  obtain ⟨M,_,hm⟩ := ChebFamily.Compact.bounded hs
  have hb (v : E) : ‖l v‖ ≤ M * ‖v‖ := by
    rw [hi,Real.norm_eq_abs,abs_mul,abs_norm,mul_comm M]
    exact mul_le_mul_of_nonneg_left (avg_bound h.1 (hm _ (hu v))) (norm_nonneg _)
  let L := l.mkContinuous M hb
  refine ⟨L,fun _ => rfl,?_⟩
  apply hasFDerivAt_iff_tendsto.mpr
  apply tendsto_nhds_iff_seq_tendsto.mpr
  intro v ht
  have ht' : Tendsto (fun n => ‖v n‖) atTop (𝓝 0) := by simpa using ht.norm
  have hc' : ∀ g ∈ T '' Metric.closedBall 0 1, Continuous g := by
    rintro _ ⟨w,_,rfl⟩
    exact hc w
  have hl := uniform_variation hF h hs hc' (g:=fun n => T (u (v n))) (fun n => hu _) ht'
  refine hl.congr' (Eventually.of_forall fun n => ?_)
  have hf : perturb F (T (u (v n))) ‖v n‖ = field F + T (v n) := by
    change field F + ‖v n‖ • T (u (v n)) = _
    rw [← map_smul,hv]
  simp only [Function.comp_apply,hf,abs_norm,sub_zero,map_zero,add_zero,Real.norm_eq_abs]
  rw [← hi]
  rfl

#print axioms uniform_variation
#print axioms lipschitz_variation
#print axioms frechet
end ChebUnit
end
