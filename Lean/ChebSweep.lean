import DualLimits

/-!
Transfer from a swept probability to the original measure. The hypothesis
is the one-sided potential comparison on the swept distribution.
This file does not assume an energy identity for balayage.
-/
noncomputable section
open MeasureTheory Real Filter LogKernel
open scoped Classical
namespace ChebSweep

def U (σ : Measure ℂ) (x : ℂ) := ∫ y, log ‖x-y‖ ∂σ

variable {ν σ : Measure ℂ} [IsProbabilityMeasure ν] [IsProbabilityMeasure σ]
variable {C H e : ℝ}

lemma comparison (h : RegularPair ν σ) (hs : ∀ᵐ x ∂ν, U σ x ≤ U ν x + C) :
    energy ν σ ≤ energy ν ν + C := by
  have ha : Integrable (U σ) ν := h.ab.integral_prod_left
  have hb : Integrable (U ν) ν := h.aa.integral_prod_left
  have hh := integral_mono_ae ha (hb.add (integrable_const C)) hs
  simp only [Pi.add_apply] at hh
  rw [integral_add hb (integrable_const C),integral_const,probReal_univ,one_smul] at hh
  unfold energy
  rw [integral_prod _ h.ab,integral_prod _ h.aa]
  exact hh

variable [NullSingletonClass ν] [NullSingletonClass σ]

theorem transfer (h : RegularPair ν σ)
    (hs : ∀ᵐ x ∂ν, U σ x ≤ U ν x + C)
    (hl : 0 ≤ energy σ σ + 2*H)
    (hu : energy ν ν + 2*(H+C) ≤ e) :
    0 ≤ gap ν σ ∧ gap ν σ + (energy σ σ + 2*H) ≤ e ∧
      gap ν σ ≤ e ∧ energy σ σ + 2*H ≤ e := by
  have hc := comparison h hs
  have hn := conditional_negative ν σ h.left h.right h.aa h.bb h.ab h.mass
  unfold gap
  refine ⟨?_,?_,?_,?_⟩ <;> linarith

theorem rigidity (h : RegularPair ν σ)
    (hs : ∀ᵐ x ∂ν, U σ x ≤ U ν x + C)
    (hl : 0 ≤ energy σ σ + 2*H)
    (hu : energy ν ν + 2*(H+C) ≤ 0) :
    ν = σ ∧ energy σ σ + 2*H = 0 := by
  obtain ⟨ha,_,hb,hc⟩ := transfer h hs hl hu
  refine ⟨(equality_iff ν σ h.left h.right h.aa h.bb h.ab h.mass).mp ?_,le_antisymm hc hl⟩
  unfold gap at ha hb
  linarith

theorem limit {a b : ℕ → Measure ℂ}
    [∀ k, IsProbabilityMeasure (a k)] [∀ k, IsProbabilityMeasure (b k)]
    [∀ k, NullSingletonClass (a k)] [∀ k, NullSingletonClass (b k)]
    {μ ρ : Measure ℂ} [IsFiniteMeasure μ] [IsFiniteMeasure ρ]
    (ha : Tests a μ) (hb : Tests b ρ)
    (h : ∀ k, RegularPair (a k) (b k)) {A B ε : ℕ → ℝ}
    (hs : ∀ k, ∀ᵐ x ∂a k, U (b k) x ≤ U (a k) x + B k)
    (hl : ∀ k, 0 ≤ energy (b k) (b k) + 2*A k)
    (hu : ∀ k, energy (a k) (a k) + 2*(A k+B k) ≤ ε k)
    (he : Tendsto ε atTop (nhds 0)) : μ = ρ :=
  same_limit a b h ha hb he (fun k => (transfer (h k) (hs k) (hl k) (hu k)).2.2.1)

#print axioms comparison
#print axioms transfer
#print axioms rigidity
#print axioms limit
end ChebSweep
