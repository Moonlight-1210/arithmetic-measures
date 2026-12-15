import TraceStability
import TraceTail

/-!
Final implications for the trace objective.

SmithBound is an external mathematical hypothesis, used only to supply
finite nonnegative self energy and diffuseness for compact arithmetic
probabilities. SharpAt expresses approximation by normalized ordinary
finite duals. The existence of an optimizer is an explicit extra input
to the existence-and-uniqueness statement.

The definition of admissible includes integrability of every log test
and excludes mass on each of its zero sets. The theorem root_convention
proves that arbitrary reassignment of the value at a root has no effect.
-/
noncomputable section
open MeasureTheory Real TraceEmbedding TraceSupport TraceTail TraceRate TraceStability
open scoped Classical
namespace TraceConsequences

/-- Probability on the nonnegative half-line, finite first moment, all
log tests integrable with nonnegative integral, and no mass at their zeros. -/
def admissible (μ : Measure ℝ) : Prop :=
  IsProbabilityMeasure μ ∧ Arithmetic μ ∧ offRoots μ

/-- The exact external energy assertion needed for specialization to
arithmetic probabilities without finite-energy hypotheses. -/
def SmithBound : Prop :=
  ∀ μ : Measure ℝ, admissible μ → IsCompact μ.support →
    NullSingletonClass μ ∧ TraceGood.finiteLog μ ∧ 0 ≤ energy μ

variable {μ ν : Measure ℝ} {L δ : ℝ}

lemma offRoots_iff : offRoots μ ↔ ∀ p : TraceRoots.P, p ≠ 0 →
    μ {x : ℝ | Polynomial.aeval (x:ℂ) p = 0} = 0 := by
  simp only [offRoots,ae_iff,ne_eq,not_not]

lemma diffuse_admissible [IsProbabilityMeasure μ] [NullSingletonClass μ] :
    admissible μ ↔ Arithmetic μ :=
  ⟨fun h => h.2.1,fun h => ⟨inferInstance,h,offRoots_of_diffuse⟩⟩

/-- Finiteness, value and sign of each integral are unchanged if any
real values are chosen on its zero set, even values depending on the root. -/
theorem root_convention (hm : admissible μ) (p : TraceRoots.P) (hp : p ≠ 0)
    (f : ℝ → ℝ) (hf : ∀ x : ℝ, Polynomial.aeval (x:ℂ) p ≠ 0 →
      f x = log ‖Polynomial.aeval (x:ℂ) p‖) :
    Integrable f μ ∧
    (∫ x : ℝ, f x ∂μ) = (∫ x : ℝ, log ‖Polynomial.aeval (x:ℂ) p‖ ∂μ) ∧
    0 ≤ ∫ x : ℝ, f x ∂μ := by
  have he : f =ᵐ[μ] (fun x : ℝ => log ‖Polynomial.aeval (x:ℂ) p‖) :=
    (hm.2.2 p hp).mono (fun x hx => hf x hx)
  exact ⟨(hm.2.1.finite p hp).congr he.symm,integral_congr_ae he,
    (hm.2.1.lower p hp).trans_eq (integral_congr_ae he.symm)⟩

/-- The sharp inequality lower bound applies to all admissible probabilities. -/
theorem optimality (h : SharpAt L) (hm : admissible μ) : L ≤ mean μ := by
  have := hm.1
  exact weak_duality h hm.2.1 hm.2.2

lemma eligible (smith : SmithBound) (hm : admissible μ) (hk : IsCompact μ.support) :
    NullSingletonClass μ ∧ Eligible μ := by
  obtain ⟨ha,hf,hs⟩ := smith μ hm hk
  exact ⟨ha,hm.2.1,hf,hs⟩

/-- The upper support bound is established before invoking SmithBound. -/
lemma attained (smith : SmithBound) (h : SharpAt L)
    (hm : admissible μ) (he : mean μ ≤ L) :
    attains L μ ∧ μ.support ⊆ Set.Icc 0 cutoff ∧ IsCompact μ.support := by
  have := hm.1
  have hK := compact h hm.2.1 hm.2.2 he
  obtain ⟨ha,hf⟩ := eligible smith hm hK
  exact ⟨⟨hm.1,ha,hf,le_antisymm he (optimality h hm)⟩,
    support_bound h hm.2.1 hm.2.2 he,hK⟩

/-- No support, diffuseness or finite-energy assumption on the two inputs. -/
theorem rigidity (smith : SmithBound) (h : SharpAt L)
    (hm : admissible μ) (hn : admissible ν) (he : mean μ ≤ L) (hf : mean ν ≤ L) :
    μ = ν ∧ energy μ = 0 ∧ μ.support ⊆ Set.Icc 0 cutoff ∧ IsCompact μ.support := by
  obtain ⟨ha,hs,hk⟩ := attained smith h hm he
  have hb := (attained smith h hn hf).1
  exact ⟨(TraceStability.rigidity h).2 _ _ ha hb,
    (TraceStability.rigidity h).1 _ ha,hs,hk⟩

/-- The optimal arithmetic probability is unique and has zero energy,
given an attained value and the external inputs above. -/
theorem unique_minimum (smith : SmithBound) (h : SharpAt L)
    (hex : ∃ η : Measure ℝ, admissible η ∧ mean η ≤ L) :
    ∃ η : Measure ℝ, admissible η ∧ mean η = L ∧ energy η = 0 ∧ IsCompact η.support ∧
      ∀ σ : Measure ℝ, admissible σ → L ≤ mean σ ∧ (mean σ = L ↔ σ = η) := by
  obtain ⟨η,hη,he⟩ := hex
  have hv := le_antisymm he (optimality h hη)
  obtain ⟨_,hz,_,hk⟩ := rigidity smith h hη hη he he
  refine ⟨η,hη,hv,hz,hk,fun σ hσ => ⟨optimality h hσ,?_,?_⟩⟩
  · exact fun hσ' => (rigidity smith h hσ hη hσ'.le he).1
  rintro rfl
  exact hv

/-- The existing quantitative estimate specialized via the same external
compact energy theorem. The constant is independent of both supports. -/
theorem compact_gap (smith : SmithBound) (h : SharpAt L)
    (hm : admissible μ) (hn : admissible ν)
    (hkm : IsCompact μ.support) (hkn : IsCompact ν.support)
    (hδ : 0 < δ) (hsmall : δ ≤ δ₀)
    (he : mean μ ≤ L+δ) (hf : mean ν ≤ L+δ) :
    LogKernel.gap (emb μ) (emb ν) ≤ 4*(TraceRate.constant (L+1) / log (log (1/δ))) := by
  have := hm.1
  have := hn.1
  obtain ⟨ha,hi⟩ := eligible smith hm hkm
  obtain ⟨hb,hj⟩ := eligible smith hn hkn
  exact gap_bound h hi hj hδ hsmall he hf

#print axioms root_convention
#print axioms rigidity
#print axioms unique_minimum
#print axioms compact_gap
end TraceConsequences
end

