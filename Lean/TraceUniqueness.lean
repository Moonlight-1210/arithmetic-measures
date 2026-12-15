import TraceClosure
import LogCross

/-!
Zero energy and uniqueness of an arithmetic minimizer from normalized
dual approximation and nonnegative self energies. The proof requires no
dual or energy information about the midpoint as a separate hypothesis.
-/
noncomputable section
open MeasureTheory Real TraceEmbedding TraceSupport TraceOsc
open scoped ENNReal
namespace TraceUniqueness

def mid (μ ν : Measure ℝ) := (2:ℝ≥0∞)⁻¹ • (μ + ν)
variable {μ ν : Measure ℝ}
instance (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (mid μ ν) := by
  constructor
  rw [mid,Measure.smul_apply,Measure.add_apply,measure_univ,measure_univ,one_add_one_eq_two,
    smul_eq_mul,ENNReal.inv_mul_cancel (by norm_num) (by finiteness)]

instance (μ ν : Measure ℝ) [NullSingletonClass μ] [NullSingletonClass ν] :
    NullSingletonClass (mid μ ν) := by
  constructor
  intro x
  rw [mid,Measure.smul_apply,Measure.add_apply,measure_singleton,measure_singleton,
    zero_add,smul_zero]

lemma midpoint_int {f : ℝ → ℝ} (h : Integrable f μ) (g : Integrable f ν) :
    (∫ x, f x ∂mid μ ν) = ((∫ x, f x ∂μ) + ∫ x, f x ∂ν)/2 := by
  rw [mid,integral_smul_measure,integral_add_measure h g,smul_eq_mul,ENNReal.toReal_inv]
  norm_num
  ring

lemma midpoint_arithmetic (hm : Arithmetic μ) (hn : Arithmetic ν) :
    Arithmetic (mid μ ν) := by
  constructor
  · apply ae_iff.mpr
    rw [mid,Measure.smul_apply,Measure.add_apply,ae_iff.mp hm.nonnegative,
      ae_iff.mp hn.nonnegative,zero_add,smul_zero]
  · exact (hm.first.add_measure hn.first).smul_measure (by finiteness)
  · intro p hp
    exact ((hm.finite p hp).add_measure (hn.finite p hp)).smul_measure (by finiteness)
  · intro p hp
    rw [midpoint_int (hm.finite p hp) (hn.finite p hp)]
    exact div_nonneg (add_nonneg (hm.lower p hp) (hn.lower p hp)) (by norm_num)

lemma sharp_of_le (h : Sharp μ) (he : (∫ x, x ∂ν) ≤ ∫ x, x ∂μ) : Sharp ν := by
  intro ε hε
  obtain ⟨A,a,b,ho,ha,hd,hs,hb⟩ := h ε hε
  exact ⟨A,a,b,ho,ha,hd,hs,(show TraceBridge.err ν b ≤ ε from by unfold TraceBridge.err at *; linarith)⟩

lemma midpoint_sharp (hm : Arithmetic μ) (hn : Arithmetic ν) (h : Sharp μ) (g : Sharp ν) :
    Sharp (mid μ ν) := by
  rcases le_total (∫ x, x ∂ν) (∫ x, x ∂μ) with h₁|h₂
  · apply sharp_of_le h
    rw [midpoint_int hm.first hn.first]
    linarith
  · apply sharp_of_le g
    rw [midpoint_int hm.first hn.first]
    linarith

variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

lemma unembed (h : LogKernel.good (emb μ) (emb μ)) : TraceGood.finiteLog μ := by
  have hf : Measurable (fun u : ℂ × ℂ => log ‖u.1-u.2‖) := by fun_prop
  have hm := Complex.measurable_ofReal
  rw [LogKernel.good,emb,Measure.map_prod_map μ μ hm hm,
    integrable_map_measure hf.aestronglyMeasurable (hm.prodMap hm).aemeasurable] at h
  change Integrable (fun u : ℝ×ℝ => log ‖(u.1:ℂ)-(u.2:ℂ)‖) (μ.prod μ) at h
  simp only [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] at h
  exact h

lemma midpoint_energy (hi : TraceGood.finiteLog μ) (hj : TraceGood.finiteLog ν)
    (hc : LogKernel.good (emb μ) (emb ν)) :
    TraceGood.finiteLog (mid μ ν) ∧
    4*energy (mid μ ν) = energy μ + energy ν + 2*LogKernel.energy (emb μ) (emb ν) := by
  have h1 := emb_good hi
  have h2 := emb_good hj
  have h3 := (LogMixture.exchange hc).1
  have h4 := (LogMixture.exchange hc).2
  have he : emb (mid μ ν) = (2:ℝ≥0∞)⁻¹ • (emb μ + emb ν) := by
    rw [mid,emb,Measure.map_smul,Measure.map_add _ _ Complex.measurable_ofReal]
    rfl
  unfold LogKernel.good at h1 h2 hc h3
  have ht := (h1.add_measure hc).add_measure (h3.add_measure h2)
  constructor
  · apply unembed
    rw [LogKernel.good,he,Measure.prod_smul_left,Measure.prod_smul_right,
      Measure.add_prod,Measure.prod_add,Measure.prod_add]
    exact (ht.smul_measure (by finiteness)).smul_measure (by finiteness)
  rw [← emb_energy (mid μ ν), ← emb_energy μ, ← emb_energy ν]
  unfold LogKernel.energy at *
  rw [he,Measure.prod_smul_left,Measure.prod_smul_right,Measure.add_prod,
    Measure.prod_add,Measure.prod_add,integral_smul_measure,integral_smul_measure,
    integral_add_measure (h1.add_measure hc) (h3.add_measure h2),integral_add_measure h1 hc,
    integral_add_measure h3 h2,h4, smul_eq_mul,smul_eq_mul,ENNReal.toReal_inv]
  norm_num
  ring

variable [NullSingletonClass μ] [NullSingletonClass ν]

/-- The analytic implication for two actual measures, without assuming
finite mutual energy, equal means, or any certificate for their midpoint. -/
theorem uniqueness (hm : Arithmetic μ) (hn : Arithmetic ν)
    (hi : TraceGood.finiteLog μ) (hj : TraceGood.finiteLog ν)
    (hμ : 0 ≤ energy μ) (hν : 0 ≤ energy ν)
    (h : Sharp μ) (g : Sharp ν) : μ = ν ∧ energy μ = 0 := by
  have h1 := tail_int hm
  have h2 := tail_int hn
  have h3 := emb_good hi
  have h4 := emb_good hj
  have hc := LogKernel.cross_good _ _ h1 h2 h3 h4
  have heq : (emb μ).real Set.univ = (emb ν).real Set.univ := by simp
  have hk := LogKernel.conditional_negative _ _ h1 h2 h3 h4 hc heq
  have hz := LogKernel.equality_iff _ _ h1 h2 h3 h4 hc heq
  rw [emb_energy,emb_energy] at hk hz
  obtain ⟨hf,he⟩ := midpoint_energy hi hj hc
  have hmid := TraceClosure.vanishing (midpoint_arithmetic hm hn) hf
    (by linarith) (midpoint_sharp hm hn h g)
  exact ⟨emb_injective (hz.mp (by linarith)),by linarith⟩

#print axioms midpoint_energy
#print axioms uniqueness
end TraceUniqueness
