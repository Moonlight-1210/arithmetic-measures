import ChebExceptional

/-!
A fixed test that is tight at a weak limit has vanishing slack along the
rows. Only the rows far enough out to pass this test are used. Truncation
is removed under the limiting probability, without an integrability
bound uniform in the rows.
-/

noncomputable section
open MeasureTheory Real Filter TraceRoots Polynomial ChebUnit ChebExceptional
open scoped Topology
namespace ChebActiveLimit

variable {μ : ProbabilityMeasure ℝ} {J : ℝ} {R : P}
  {σ : ℕ → ProbabilityMeasure ℝ} {H : ℕ → ℝ} {F : ℂ → ℂ}

def clip (R : P) (k : ℕ) (x : ℝ) :=
  log (max (exp (-(k:ℝ))) ‖aeval (x:ℂ) R‖)

lemma cont (R : P) (k : ℕ) : Continuous (clip R k) :=
  (continuous_const.max (R.continuous_aeval.comp Complex.continuous_ofReal).norm).log
    fun _ => (lt_max_of_lt_left (exp_pos _)).ne'

lemma remove (hμ : Feasible (μ : Measure ℝ) J) (hR : R ≠ 0) :
    Tendsto (fun k => ∫ x, clip R k x ∂(μ : Measure ℝ)) atTop
      (𝓝 (∫ x : ℝ, log ‖aeval (x:ℂ) R‖ ∂(μ : Measure ℝ))) := by
  have hz := hμ.2.2.2 R hR
  apply tendsto_integral_of_dominated_convergence
    (fun x : ℝ => |log ‖aeval (x:ℂ) R‖|)
    (fun k => (cont R k).aestronglyMeasurable) (hμ.2.2.1 R hR).1.abs
  · intro k
    filter_upwards [hz] with x hx
    rw [Real.norm_eq_abs,clip]
    rcases le_total (exp (-(k:ℝ))) ‖aeval (x:ℂ) R‖ with h|h
    · rw [max_eq_right h]
    have hl := log_le_log (norm_pos_iff.mpr hx) h
    rw [log_exp] at hl
    rw [max_eq_left h,log_exp,abs_of_nonpos (neg_nonpos.mpr (Nat.cast_nonneg k))]
    exact (neg_le_neg hl).trans (neg_le_abs _)
  filter_upwards [hz] with x hx
  have ht : Tendsto (fun k : ℕ => exp (-(k:ℝ))) atTop (𝓝 0) :=
    tendsto_exp_neg_atTop_nhds_zero.comp tendsto_natCast_atTop_atTop
  apply tendsto_const_nhds.congr'
  filter_upwards [ht.eventually (gt_mem_nhds (norm_pos_iff.mpr hx))] with k hk
  rw [clip,max_eq_right hk.le]

theorem zero_of_active (hμ : Feasible (μ : Measure ℝ) J) (hr : ChebPass.Rows σ H)
    (hσ : Tendsto σ atTop (𝓝 μ)) (hH : Tendsto H atTop (𝓝 J)) (hR : R ≠ 0)
    (ha : (∫ x : ℝ, log ‖aeval (x:ℂ) R‖ ∂(μ : Measure ℝ)) = -J * R.natDegree) :
    Tendsto (fun n => slack (σ n : Measure ℝ) (H n) R) atTop (𝓝 0) := by
  apply tendsto_order.mpr
  constructor
  · intro b hb
    filter_upwards [hr.tests R hR] with n hn
    unfold slack
    linarith [hn.2.2]
  intro b hb
  have he : (∫ x : ℝ, log ‖aeval (x:ℂ) R‖ ∂(μ : Measure ℝ)) +
      J * R.natDegree < b := by linarith
  obtain ⟨k,hk⟩ := (((remove hμ hR).add_const (J * R.natDegree)).eventually
    (gt_mem_nhds he)).exists
  have ht := (hr.integral hσ _ (cont R k)).add (hH.mul_const (R.natDegree:ℝ))
  filter_upwards [hr.tests R hR,ht.eventually (gt_mem_nhds hk)] with n hn hn'
  have hae : ∀ᵐ x ∂(σ n : Measure ℝ), x ∈ I :=
    mem_of_superset Measure.support_mem_ae (hr.supp n)
  have hi : IntegrableOn (clip R k) I (σ n : Measure ℝ) :=
    (cont R k).continuousOn.integrableOn_compact isCompact_Icc
  rw [IntegrableOn,Measure.restrict_eq_self_of_ae_mem hae] at hi
  have hl := integral_mono_ae hn.2.1 hi
    (hn.1.mono fun x hx => log_le_log (norm_pos_iff.mpr hx) (le_max_right _ _))
  exact lt_of_le_of_lt (add_le_add_left hl _) hn'

theorem zero (hF : Differentiable ℂ F) (hμ : Attains F (μ : Measure ℝ) J)
    (hr : ChebPass.Rows σ H)
    (ht : Tendsto (fun n => objective F (σ n : Measure ℝ) (H n)) atTop (𝓝 (value F)))
    (hR : Low F R) :
    Tendsto (fun n => slack (σ n : Measure ℝ) (H n) R) atTop (𝓝 0) := by
  obtain ⟨hσ,hH,_⟩ := convergence hF hμ hr ht
  exact zero_of_active hμ.1 hr hσ hH hR.factor.irred.ne_zero (active hF hR hμ)

#print axioms zero_of_active
#print axioms zero

end ChebActiveLimit
