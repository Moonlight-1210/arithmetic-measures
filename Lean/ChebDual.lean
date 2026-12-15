import ChebProduct
import CompactShift

/-!
An exact minimax alternative on any compact subset of the real line.
A uniform lower bound on the sup norm of each integer polynomial gives
one probability testing all their actual logarithms simultaneously.
-/
noncomputable section
open MeasureTheory Real Filter ChebProduct Polynomial
open scoped Classical
namespace ChebDual

abbrev Index := {p : Polynomial ℤ // p ≠ 0} × ℕ

def cut (H : ℝ) (i : Index) := exp (-(i.2:ℝ) - H*i.1.val.natDegree)
def field (K : Set ℝ) (H : ℝ) (i : Index) : C(K,ℝ) where
  toFun := fun x => log (max (cut H i) ‖aeval (x:ℂ) i.1.val‖) + H*i.1.val.natDegree
  continuous_toFun := (continuous_test _ _ H (exp_pos _)).comp continuous_subtype_val

variable {K : Set ℝ} {H : ℝ}

def Tests (μ : ProbabilityMeasure K) (H : ℝ) : Prop :=
  ∀ p : Polynomial ℤ, p ≠ 0 →
    (∀ᵐ x : K ∂(μ : Measure K), aeval (x:ℂ) p ≠ 0) ∧
    Integrable (fun x : K => log ‖aeval (x:ℂ) p‖) (μ : Measure K) ∧
    -H*p.natDegree ≤ ∫ x : K, log ‖aeval (x:ℂ) p‖ ∂(μ : Measure K)

theorem certificate (hk : IsCompact K) (h : Lower K H) :
    ∃ μ : ProbabilityMeasure K, Tests μ H := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hk
  have : Nonempty K := h.nonempty.to_subtype
  have hf (n : ℕ) (t : Fin n → Index) (w : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i) :
      ∃ x : K, 0 ≤ ∑ i, w i * field K H (t i) x := by
    obtain ⟨x,hx,ht⟩ := h.weighted hk Finset.univ (fun j => (t j).1.val) w
      (fun j => cut H (t j)) (fun j _ => (t j).1.property) (fun j _ => hw j)
      (fun _ _ => exp_pos _)
    exact ⟨⟨x,hx⟩,ht⟩
  obtain ⟨μ,hμ⟩ := CompactDual.all_tests (field K H) hf
  refine ⟨μ,fun p hp => ?_⟩
  have hc : Continuous (fun x : K => aeval (x:ℂ) p) :=
    (p.continuous_aeval.comp Complex.continuous_ofReal).comp continuous_subtype_val
  obtain ⟨hz,hi,hl⟩ := CompactLog.shifted (μ := (μ : Measure K)) hc.norm
    (fun _ => norm_nonneg _) (H*p.natDegree) (fun n => hμ (⟨p,hp⟩,n))
  exact ⟨hz.mono (fun _ hx => norm_pos_iff.mp hx),hi,by rwa [neg_mul]⟩

theorem lower (hk : IsCompact K) {μ : ProbabilityMeasure K} (h : Tests μ H) :
    Lower K H := by
  intro p hp
  obtain ⟨hz,hi,hl⟩ := h p hp
  obtain ⟨z,hz'⟩ := hz.exists
  have hne : K.Nonempty := ⟨z.val,z.property⟩
  obtain ⟨x,hx,hm⟩ := hk.exists_isMaxOn hne
    (p.continuous_aeval.comp Complex.continuous_ofReal).norm.continuousOn
  have hu (y : K) : ‖aeval (y:ℂ) p‖ ≤ ‖aeval (x:ℂ) p‖ := hm y.property
  have hx' := (norm_pos_iff.mpr hz').trans_le (hu z)
  refine ⟨x,hx,(Real.le_log_iff_exp_le hx').mp ?_⟩
  have ht := integral_mono_ae hi (integrable_const (log ‖aeval (x:ℂ) p‖))
    (hz.mono fun y hy => log_le_log (norm_pos_iff.mpr hy) (hu y))
  rw [integral_const,probReal_univ,one_smul] at ht
  exact hl.trans ht

theorem alternative (hk : IsCompact K) :
    Lower K H ↔ ∃ μ : ProbabilityMeasure K, Tests μ H :=
  ⟨certificate hk,fun ⟨_,h⟩ => lower hk h⟩

#print axioms certificate
#print axioms lower
#print axioms alternative
end ChebDual
