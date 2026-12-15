import ChebUnit

/-!
A finite mixture of interval probabilities, one for each complex conjugate.
All averaging is over the finite root set. The family itself need not
depend measurably on its complex parameter.
-/

noncomputable section
open MeasureTheory Filter Real TraceRoots TraceNormalize ChebUnit
open scoped Classical ENNReal
namespace SweepMix

def mix (R : P) (β : ℂ → Measure ℝ) : Measure ℝ :=
  (R.natDegree : ℝ≥0∞)⁻¹ • ∑ z ∈ rootsOf R, β z

variable {R : P} {β : ℂ → Measure ℝ}

theorem probability (hR : Factor R) (hβ : ∀ z, IsProbabilityMeasure (β z)) :
    IsProbabilityMeasure (mix R β) := by
  constructor
  rw [mix,Measure.smul_apply,smul_eq_mul]
  simp only [Measure.finsetSum_apply,measure_univ,
    Finset.sum_const,nsmul_eq_mul,mul_one,count_roots hR.simple]
  exact ENNReal.inv_mul_cancel (by exact_mod_cast hR.degree.ne') (by finiteness)

theorem ae (_hR : Factor R) {p : ℝ → Prop}
    (hp : ∀ z ∈ rootsOf R, ∀ᵐ x ∂β z, p x) : ∀ᵐ x ∂mix R β, p x :=
  Measure.ae_smul_measure (ae_finsetSum_measure_iff.mpr hp) _

theorem support (hR : Factor R) (hI : ∀ z, (β z).support ⊆ I) :
    (mix R β).support ⊆ I :=
  Measure.support_subset_of_isClosed isClosed_Icc
    (ae hR fun z _ => mem_of_superset Measure.support_mem_ae (hI z))

theorem integrable (hR : Factor R) {f : ℝ → ℝ}
    (hi : ∀ z ∈ rootsOf R, Integrable f (β z)) : Integrable f (mix R β) :=
  (integrable_finsetSum_measure.mpr hi).smul_measure
    (ENNReal.inv_ne_top.mpr (by exact_mod_cast hR.degree.ne'))

theorem integral (_hR : Factor R) {f : ℝ → ℝ}
    (hi : ∀ z ∈ rootsOf R, Integrable f (β z)) :
    (∫ x, f x ∂mix R β) = (∑ z ∈ rootsOf R, ∫ x, f x ∂β z) / R.natDegree := by
  rw [mix,integral_smul_measure,integral_finsetSum_measure hi,
    ENNReal.toReal_inv,ENNReal.toReal_natCast,smul_eq_mul,div_eq_inv_mul]

lemma cont_int {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h : μ.support ⊆ I) {f : ℝ → ℝ} (hf : Continuous f) : Integrable f μ := by
  have hae : ∀ᵐ x ∂μ, x ∈ I := mem_of_superset Measure.support_mem_ae h
  have hi : IntegrableOn f I μ := hf.continuousOn.integrableOn_compact isCompact_Icc
  rwa [IntegrableOn,Measure.restrict_eq_self_of_ae_mem hae] at hi

lemma prod_int {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : μ.support ⊆ I) (k : ν.support ⊆ I) {f : ℝ × ℝ → ℝ} (hf : Continuous f) :
    Integrable f (μ.prod ν) := by
  have hm : ∀ᵐ x ∂μ, x ∈ I := mem_of_superset Measure.support_mem_ae h
  have hn : ∀ᵐ y ∂ν, y ∈ I := mem_of_superset Measure.support_mem_ae k
  have hp : ∀ᵐ p ∂μ.prod ν, p ∈ I ×ˢ I := by
    rw [Measure.ae_prod_iff_ae_ae (show MeasurableSet {p : ℝ × ℝ | p ∈ I ×ˢ I}
      from measurableSet_Icc.prod measurableSet_Icc)]
    exact hm.mono fun _ hx => hn.mono fun _ hy => ⟨hx,hy⟩
  have hi : IntegrableOn f (I ×ˢ I) (μ.prod ν) :=
    hf.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  rwa [IntegrableOn,Measure.restrict_eq_self_of_ae_mem hp] at hi

theorem prod_integral {S : P} (hR : Factor R) (hS : Factor S)
    (hβ : ∀ z, IsProbabilityMeasure (β z))
    (hI : ∀ z, (β z).support ⊆ I) {f : ℝ × ℝ → ℝ} (hf : Continuous f) :
    (∫ p, f p ∂(mix R β).prod (mix S β)) =
      (∑ z ∈ rootsOf R, ∑ w ∈ rootsOf S, ∫ p, f p ∂(β z).prod (β w)) /
        ((R.natDegree : ℝ) * S.natDegree) := by
  have := probability hR hβ
  have := probability hS hβ
  have hs := support hS hI
  have hi (z : ℂ) (_ : z ∈ rootsOf R) :=
    (prod_int (hI z) hs hf).integral_prod_left
  rw [integral_prod _ (prod_int (support hR hI) hs hf),integral hR hi]
  conv_rhs => rw [mul_comm (R.natDegree : ℝ),← div_div, Finset.sum_div]
  apply congrArg (fun t : ℝ => t / R.natDegree)
  refine Finset.sum_congr rfl fun z _ => ?_
  have hj (w : ℂ) (_ : w ∈ rootsOf S) :=
    (prod_int (hI z) (hI w) hf).integral_prod_right
  rw [← integral_prod _ (prod_int (hI z) hs hf),
    integral_prod_symm _ (prod_int (hI z) hs hf),integral hS hj]
  apply congrArg (fun t : ℝ => t / S.natDegree)
  exact Finset.sum_congr rfl fun w _ => (integral_prod_symm _ (prod_int (hI z) (hI w) hf)).symm

#print axioms probability
#print axioms ae
#print axioms support
#print axioms integrable
#print axioms integral
#print axioms prod_integral
end SweepMix
