import TraceRate
import TraceUniqueness
import DualLimits

/-!
Uniform control of the energy distance between two near-extremal laws.
No candidate for the minimizing distribution has to be known. The last
statement packages exactly the external inputs of the two trace conjectures.
-/
noncomputable section
open MeasureTheory Real TraceSupport TraceEmbedding TraceRate TraceUniqueness
open scoped Classical
namespace TraceStability

variable {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [NullSingletonClass μ] [NullSingletonClass ν] {L δ : ℝ}

/-- Conditions on one probability. The energy sign and the integrability
of the log kernel are stated independently of any analytic conclusion. -/
structure Eligible (ρ : Measure ℝ) : Prop where
  arith : Arithmetic ρ
  finite : TraceGood.finiteLog ρ
  sign : 0 ≤ energy ρ

lemma pair (hm : Eligible μ) (hn : Eligible ν) :
    LogKernel.RegularPair (emb μ) (emb ν) := by
  have ha := tail_int hm.arith
  have hb := tail_int hn.arith
  have hi := emb_good hm.finite
  have hj := emb_good hn.finite
  exact ⟨ha,hb,hi,hj,LogKernel.cross_good _ _ ha hb hi hj,by simp⟩

theorem gap_bound (h : SharpAt L) (hm : Eligible μ) (hn : Eligible ν)
    (hδ : 0 < δ) (hs : δ ≤ δ₀) (hx : mean μ ≤ L+δ) (hy : mean ν ≤ L+δ) :
    LogKernel.gap (emb μ) (emb ν) ≤ 4 * (TraceRate.constant (L+1) / log (log (1/δ))) := by
  obtain ⟨hi,he⟩ := midpoint_energy hm.finite hn.finite (pair hm hn).ab
  have he' : mean (mid μ ν) ≤ L+δ := by
    unfold mean at *
    rw [midpoint_int hm.arith.first hn.arith.first]
    linarith
  have hrate := near_minimum h (midpoint_arithmetic hm.arith hn.arith) hi hδ hs he'
  rw [LogKernel.gap,emb_energy,emb_energy]
  linarith [hm.sign,hn.sign]

theorem statistic_bound (h : SharpAt L) (hm : Eligible μ) (hn : Eligible ν)
    (hδ : 0 < δ) (hs : δ ≤ δ₀) (hx : mean μ ≤ L+δ) (hy : mean ν ≤ L+δ)
    {n : ℕ} (w : Fin (n+1) → Fin 6) :
    ((∫ x, LogKernel.mon w x ∂emb μ) - (∫ x, LogKernel.mon w x ∂emb ν))^2 ≤
      8*((n:ℝ)+1) * (TraceRate.constant (L+1) / log (log (1/δ))) := by
  have hg := gap_bound h hm hn hδ hs hx hy
  refine (LogKernel.word_estimate (pair hm hn) w).trans ?_
  exact (mul_le_mul_of_nonneg_left hg (show 0 ≤ 2*((n:ℝ)+1) by positivity)).trans
    (le_of_eq (by ring))

omit [IsProbabilityMeasure μ] [NullSingletonClass μ] in
lemma sharp_of_mean (h : SharpAt L) (he : mean μ = L) : TraceOsc.Sharp μ := by
  intro ε hε
  obtain ⟨A,a,b,ho,ha,hd,hs,hb⟩ := h ε hε
  unfold mean at he
  exact ⟨A,a,b,ho,ha,hd,hs,by unfold TraceBridge.err; linarith⟩

def attains (L : ℝ) (ρ : Measure ℝ) : Prop :=
  IsProbabilityMeasure ρ ∧ NullSingletonClass ρ ∧ Eligible ρ ∧ mean ρ = L

theorem rigidity (h : SharpAt L) :
    (∀ ρ, attains L ρ → energy ρ = 0) ∧
    (∀ ρ σ, attains L ρ → attains L σ → ρ = σ) := by
  constructor
  · rintro ρ ⟨hρ,ha,he,hL⟩
    exact TraceClosure.vanishing he.arith he.finite he.sign (sharp_of_mean h hL)
  · rintro ρ σ ⟨hρ,ha,he,hL⟩ ⟨hσ,hb,hf,hL'⟩
    exact (uniqueness he.arith hf.arith he.finite hf.finite he.sign hf.sign
      (sharp_of_mean h hL) (sharp_of_mean h hL')).1

theorem unique_of_exists (h : SharpAt L) (hex : ∃ ρ, attains L ρ) :
    (∃! ρ, attains L ρ) ∧ ∀ ρ, attains L ρ → energy ρ = 0 := by
  obtain ⟨ρ,hρ⟩ := hex
  exact ⟨⟨ρ,hρ,fun σ hσ => (rigidity h).2 _ _ hσ hρ⟩,(rigidity h).1⟩

#print axioms gap_bound
#print axioms statistic_bound
#print axioms rigidity
#print axioms unique_of_exists
end TraceStability
