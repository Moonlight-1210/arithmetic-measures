import SweepLimit

/-!
The Green function of [0,1] in terms of the two focal distances.
The Green score restricts to the original weighted orbit objective.
For the zero field this yields the global lower bound and a conditional
equidistribution statement for arbitrary complex conjugate sets.
-/
noncomputable section
open Real Filter MeasureTheory TraceRoots TraceNormalize ChebUnit ChebStability
open SweepBase SweepHeight SweepConjugates SweepLimit
open scoped Classical Topology
namespace SweepClassical

/-- No inverse branch occurs on the right side. -/
theorem exp_G (z : ℂ) :
    exp (G z) = ‖z‖ + ‖z-1‖ + sqrt ((‖z‖ + ‖z-1‖)^2 - 1) := by
  have he := ChebBernstein.ellipse (u_ne z)
  rw [J_u] at he
  have hp := norm_pos_iff.mpr (u_ne z)
  have hl : 0 ≤ (‖u z‖⁻¹ - ‖u z‖)/2 := by
    linarith [(one_le_inv₀ hp).mpr (u_le z),u_le z]
  have hs : ((‖u z‖ + ‖u z‖⁻¹)/2)^2 - 1 = ((‖u z‖⁻¹ - ‖u z‖)/2)^2 := by
    linarith [inv_mul_cancel₀ hp.ne']
  rw [G,exp_neg,exp_log hp,he,hs,sqrt_sq hl]
  ring

theorem green (z : ℂ) :
    G z = log (‖z‖ + ‖z-1‖ + sqrt ((‖z‖ + ‖z-1‖)^2 - 1)) := by
  rw [← exp_G,log_exp]

theorem continuous_G : Continuous G := by
  have h : Continuous (fun z : ℂ => exp (G z)) := by
    simp_rw [exp_G]
    fun_prop
  simpa only [log_exp] using h.log (fun z => (exp_pos _).ne')

theorem formula (R : P) :
    H R = (logLead R + ∑ z ∈ rootsOf R,
      log (‖z‖ + ‖z-1‖ + sqrt ((‖z‖ + ‖z-1‖)^2 - 1))) / R.natDegree := by
  simp_rw [H,green]

variable {R : P}

lemma root (hall : InUnit R) (z : ℂ) (hz : z ∈ rootsOf R) :
    G z = 0 ∧ SweepDisk.β z = Measure.dirac z.re := by
  obtain ⟨he,hx⟩ := hall z (by simpa [rootsOf] using hz)
  exact ⟨(congrArg G he).trans (SweepMetric.G_zero hx),
    (congrArg SweepDisk.β he).trans (SweepMetric.beta_eq hx)⟩

lemma height_eq (hall : InUnit R) : H R = height R := by
  rw [H,Finset.sum_eq_zero (fun z hz => (root hall z hz).1),add_zero,height]

theorem score_eq (F : ℂ → ℂ) (hR : Factor R) (hall : InUnit R) :
    score F R = orbitValue F R := by
  have hi (z : ℂ) (hz : z ∈ rootsOf R) : Integrable (field F) (SweepDisk.β z) := by
    rw [(root hall z hz).2]
    exact integrable_dirac (by finiteness)
  have he (z : ℂ) (hz : z ∈ rootsOf R) :
      (∫ x, field F x ∂SweepDisk.β z) = field F z.re := by
    rw [(root hall z hz).2,integral_dirac]
  rw [score,objective,height_eq hall,height,SweepMix.integral hR hi,Finset.sum_congr rfl he,
    sum_roots hR.simple,orbitValue,add_div]

theorem restriction (F : ℂ → ℂ) (hR : Factor R) (hall : InUnit R) :
    score F R = orbitValue F R ∧ H R = height R :=
  ⟨score_eq F hR hall,height_eq hall⟩

theorem score_zero (R : P) : score (fun _ => 0) R = H R := by
  simp [score,objective,field]

variable {S T : ℕ → P}

theorem eventual (hs : ∀ n, Factor (S n)) (hinj : Function.Injective S)
    {b : ℝ} (hb : b < ChebValue.value I) :
    ∀ᶠ n in atTop, b ≤ H (S n) := by
  have hF : Differentiable ℂ (fun _ : ℂ => (0:ℂ)) := differentiable_const _
  rw [← value_zero] at hb
  exact (SweepLimit.eventual hF hs hinj hb).mono fun n hn => hn.trans_eq (score_zero _)

theorem global_orbits :
    ∃ μ : ProbabilityMeasure ℝ, Feasible (μ : Measure ℝ) (ChebValue.value I) ∧
    ∀ (S : ℕ → P) (hs : ∀ n, Factor (S n)), Function.Injective S →
      Tendsto (fun n => H (S n)) atTop (𝓝 (ChebValue.value I)) →
      Tendsto (fun n => orbit (S n) (hs n)) atTop (𝓝 (lift μ)) ∧
      Tendsto (fun n => SweepMetric.W (S n)) atTop (𝓝 (ChebValue.value I)) ∧
      Tendsto (fun n => loss (S n)) atTop (𝓝 0) ∧
      Tendsto (fun n => log |((S n).discr:ℝ)| / ((S n).natDegree:ℝ)^2) atTop (𝓝 0) ∧
      Tendsto (fun n => ((S n).natDegree:ℝ)) atTop atTop ∧
      ∀ δ : ℝ, 0 < δ →
        Tendsto (fun n => (((rootsOf (S n)).filter (fun z => δ ≤ G z)).card:ℝ) /
          (S n).natDegree) atTop (𝓝 0) := by
  have hF : Differentiable ℂ (fun _ : ℂ => (0:ℂ)) := differentiable_const _
  obtain ⟨μ,J,hμ,hw⟩ := SweepLimit.global_orbits hF
  have he : J = ChebValue.value I := by simpa [objective,field,value_zero] using hμ.2
  subst J
  refine ⟨μ,hμ.1,?_⟩
  intro S hs hinj ht
  obtain ⟨ho,_,hW,hd,hD⟩ := hw S hs hinj (by simpa only [score_zero,value_zero] using ht)
  exact ⟨ho,hW,hd,hD,SweepHeight.degree hs hinj ht,fun _ hδ => SweepMetric.proportion hd hδ⟩

theorem resultants (hs : ∀ n, Factor (S n)) (his : Function.Injective S)
    (h₁ : Tendsto (fun n => H (S n)) atTop (𝓝 (ChebValue.value I)))
    (ht : ∀ n, Factor (T n)) (hit : Function.Injective T)
    (h₂ : Tendsto (fun n => H (T n)) atTop (𝓝 (ChebValue.value I)))
    (hne : ∀ᶠ n in atTop, S n ≠ T n) :
    Tendsto (fun n => log |((Polynomial.resultant (S n) (T n) (S n).natDegree
        (T n).natDegree : ℤ) : ℝ)| / (((S n).natDegree:ℝ) * (T n).natDegree))
      atTop (𝓝 0) := by
  have hF : Differentiable ℂ (fun _ : ℂ => (0:ℂ)) := differentiable_const _
  exact SweepLimit.resultants hF hs his (by simpa only [score_zero,value_zero] using h₁)
    ht hit (by simpa only [score_zero,value_zero] using h₂) hne

#print axioms exp_G
#print axioms continuous_G
#print axioms formula
#print axioms restriction
#print axioms SweepClassical.eventual
#print axioms SweepClassical.global_orbits
#print axioms SweepClassical.resultants
end SweepClassical
