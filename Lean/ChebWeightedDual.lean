import ChebWeighted
import ChebCertificate

/-! A minimax formula for actual-degree weighted integer Chebyshev
polynomials on any real compact set. -/
noncomputable section
open Real MeasureTheory Filter Polynomial
open scoped Classical
namespace ChebWeighted
variable {K : Set ℝ} {W : ℝ → ℝ}

def avg (μ : ProbabilityMeasure K) (W : ℝ → ℝ) : ℝ :=
  ∫ x : K, W x ∂(μ : Measure K)

def ct (K : Set ℝ) (hw : Continuous W) (i : Index) : C(K,ℝ) :=
  ⟨fun x => test W i x, (test_cont hw i).comp continuous_subtype_val⟩

private lemma split (p : P) {x : ℝ} (hx : aeval (x:ℂ) p ≠ 0) :
    log (normAt p W x) = log ‖aeval (x:ℂ) p‖ + W x*p.natDegree := by
  rw [normAt,log_mul (exp_pos _).ne' (norm_ne_zero_iff.mpr hx),log_exp,add_comm]

private lemma intW (hk : IsCompact K) (hw : Continuous W) (μ : ProbabilityMeasure K) :
    Integrable (fun x : K => W x) (μ : Measure K) := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hk
  exact (hw.comp continuous_subtype_val).integrable_of_hasCompactSupport (.of_compactSpace _)

theorem certificate (hk : IsCompact K) (hw : Continuous W) (h : Lower K W) :
    ∃ μ : ProbabilityMeasure K, ChebDual.Tests μ (avg μ W) := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hk
  have : Nonempty K := h.nonempty.to_subtype
  have hd (n : ℕ) (t : Fin n → Index) (w : Fin n → ℝ) (hn : ∀ i, 0 ≤ w i) :
      ∃ x : K, 0 ≤ ∑ i, w i * ct K hw (t i) x := by
    obtain ⟨x,hx,he⟩ := h.weighted hk hw n t w hn
    exact ⟨⟨x,hx⟩,he⟩
  obtain ⟨μ,hμ⟩ := CompactDual.all_tests _ hd
  refine ⟨μ,fun p hp => ?_⟩
  let g := fun x : K => normAt p W x
  have hc : Continuous g := (cont p hw).comp continuous_subtype_val
  obtain ⟨ha,hi,hb⟩ := CompactLog.remove (μ := (μ : Measure K)) hc
    (fun _ => mul_nonneg (exp_pos _).le (norm_nonneg _)) (fun n => hμ (⟨p,hp⟩,n))
  have hz : ∀ᵐ x : K ∂(μ : Measure K), aeval (x:ℂ) p ≠ 0 := by
    filter_upwards [ha] with x hx
    exact norm_pos_iff.mp (pos_of_mul_pos_right hx (exp_pos _).le)
  have he : (fun x : K => log (g x) - W x*p.natDegree) =ᵐ[(μ : Measure K)]
      (fun x : K => log ‖aeval (x:ℂ) p‖) := by
    filter_upwards [hz] with x hx
    dsimp only [g]
    rw [split p hx,add_sub_cancel_right]
  have hj := (intW hk hw μ).mul_const (p.natDegree:ℝ)
  refine ⟨hz,(hi.sub hj).congr he,?_⟩
  rw [← integral_congr_ae he,integral_sub hi hj,integral_mul_const,avg,neg_mul]
  linarith

theorem alternative (hk : IsCompact K) (hw : Continuous W) :
    Lower K W ↔ ∃ μ : ProbabilityMeasure K, ChebDual.Tests μ (avg μ W) := by
  refine ⟨certificate hk hw,?_⟩
  rintro ⟨μ,hm⟩ p hp
  obtain ⟨hz,hi,hb⟩ := hm p hp
  obtain ⟨z,hz'⟩ := hz.exists
  obtain ⟨x,hx,hmx⟩ := hk.exists_isMaxOn ⟨z.val,z.property⟩ (cont p hw).continuousOn
  have hu (y : K) : normAt p W y ≤ normAt p W x := hmx y.property
  have hp' : 0 < normAt p W x :=
    (mul_pos (exp_pos _) (norm_pos_iff.mpr hz')).trans_le (hu z)
  refine ⟨x,hx,(Real.log_nonneg_iff hp').mp ?_⟩
  have hj := (intW hk hw μ).mul_const (p.natDegree:ℝ)
  have he : (fun y : K => log ‖aeval (y:ℂ) p‖ + W y*p.natDegree) ≤ᵐ[(μ : Measure K)]
      (fun _ => log (normAt p W x)) := by
    filter_upwards [hz] with y hy
    rw [← split p hy]
    exact log_le_log (mul_pos (exp_pos _) (norm_pos_iff.mpr hy)) (hu y)
  have hle := integral_mono_ae (hi.add hj) (integrable_const _) he
  simp only [Pi.add_apply] at hle
  rw [integral_add hi hj,integral_mul_const,integral_const,probReal_univ,one_smul] at hle
  unfold avg at hb
  linarith

#print axioms certificate
#print axioms alternative
end ChebWeighted
