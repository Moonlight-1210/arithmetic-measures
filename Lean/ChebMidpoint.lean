import TraceStability
import ChebGood
import ChebNegative

/-! Midpoint stability for two shifted systems of logarithmic tests.
Neither the midpoint tests nor the mutual energy are hypotheses. -/
noncomputable section
open MeasureTheory Real TraceEmbedding TraceUniqueness
open scoped ENNReal

namespace ChebMidpoint

variable {μ ν : Measure ℝ} {H J x y : ℝ}

lemma ae_mid {p : ℝ → Prop} (hm : ∀ᵐ z ∂μ, p z) (hn : ∀ᵐ z ∂ν, p z) :
    ∀ᵐ z ∂mid μ ν, p z := by
  rw [ae_iff,mid,Measure.smul_apply,Measure.add_apply,ae_iff.mp hm,ae_iff.mp hn,
    zero_add,smul_zero]

lemma support {K : Set ℝ} (hK : IsClosed K) (hμ : μ.support ⊆ K) (hν : ν.support ⊆ K) :
    (mid μ ν).support ⊆ K := by
  apply Measure.support_subset_of_isClosed hK
  exact ae_mid (Filter.mem_of_superset Measure.support_mem_ae hμ)
    (Filter.mem_of_superset Measure.support_mem_ae hν)

theorem tests (ht : ChebEnergy.Tests μ H) (hu : ChebEnergy.Tests ν J) :
    ChebEnergy.Tests (mid μ ν) ((H+J)/2) := by
  have := ht.1
  have := hu.1
  refine ⟨inferInstance,?_,fun p hp => ae_mid (ht.2.2 p hp) (hu.2.2 p hp)⟩
  intro p hp
  obtain ⟨hi,hl⟩ := ht.2.1 p hp
  obtain ⟨hj,hr⟩ := hu.2.1 p hp
  refine ⟨(hi.add_measure hj).smul_measure (by finiteness),?_⟩
  rw [midpoint_int hi hj]
  linarith

/-- An exact difference identity for shifted energies and rigidity when
the shifted energy at the midpoint is zero. -/
theorem stability (hfirst : Integrable (fun x : ℝ => x) μ)
    (hsecond : Integrable (fun x : ℝ => x) ν)
    (hH : 0 ≤ H) (hJ : 0 ≤ J) (ht : ChebEnergy.Tests μ H) (hu : ChebEnergy.Tests ν J) :
    LogKernel.gap (emb μ) (emb ν) + 2*(energy μ + 2*H) + 2*(energy ν + 2*J) =
      4*(energy (mid μ ν)+2*((H+J)/2)) ∧
    LogKernel.gap (emb μ) (emb ν) ≤ 4*(energy (mid μ ν)+2*((H+J)/2)) ∧
    (energy (mid μ ν)+2*((H+J)/2) = 0 → μ = ν) := by
  have := ht.1
  have := hu.1
  obtain ⟨ha,hi,hμ⟩ := ChebEnergy.log_energy_bound hH ht
  obtain ⟨hb,hj,hν⟩ := ChebEnergy.log_energy_bound hJ hu
  have h₁ := ChebNegative.tail_int hfirst
  have h₂ := ChebNegative.tail_int hsecond
  have h₃ := emb_good hi
  have h₄ := emb_good hj
  have hc := LogKernel.cross_good _ _ h₁ h₂ h₃ h₄
  have heq : (emb μ).real Set.univ = (emb ν).real Set.univ := by simp
  have hk := LogKernel.conditional_negative _ _ h₁ h₂ h₃ h₄ hc heq
  have hz := LogKernel.equality_iff _ _ h₁ h₂ h₃ h₄ hc heq
  have hm := (midpoint_energy hi hj hc).2
  rw [emb_energy,emb_energy] at hk hz
  rw [LogKernel.gap,emb_energy,emb_energy]
  refine ⟨by linarith,by linarith,?_⟩
  intro hzero
  exact emb_injective (hz.mp (by linarith))

theorem pair (hxy : x < y) (hμ : μ.support ⊆ Set.Icc x y)
    (hν : ν.support ⊆ Set.Icc x y) (hH : 0 ≤ H) (hJ : 0 ≤ J)
    (ht : ChebEnergy.Tests μ H) (hu : ChebEnergy.Tests ν J) :
    (mid μ ν).support ⊆ Set.Icc x y ∧
    ChebEnergy.Tests (mid μ ν) ((H+J)/2) ∧
    LogKernel.gap (emb μ) (emb ν) ≤ 4*(energy (mid μ ν)+2*((H+J)/2)) ∧
    (energy (mid μ ν)+2*((H+J)/2) = 0 → μ = ν) := by
  have := ht.1
  have := hu.1
  have hf := ChebGood.first (μ:=μ) hxy (Filter.mem_of_superset Measure.support_mem_ae hμ)
  have hg := ChebGood.first (μ:=ν) hxy (Filter.mem_of_superset Measure.support_mem_ae hν)
  exact ⟨support isClosed_Icc hμ hν, tests ht hu, (stability hf hg hH hJ ht hu).2⟩

#print axioms tests
#print axioms stability
#print axioms pair
end ChebMidpoint
