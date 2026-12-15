import NeonIntervalCore
import TraceUniqueness

/-!
Convexity of `FeasibleP` and `FeasibleK`, and exact concavity of logarithmic
energy under convex mixtures on a closed interval `[a, b]`.
-/

noncomputable section
open MeasureTheory Filter Finset Real Set TraceEmbedding
open RootSplit.Circle LogKernel
open scoped Topology Classical ENNReal NNReal

namespace NeonInterval

variable {ι : Type*}

/-! ### Convexity and exact energy concavity -/

def mix (t : ℝ) (μ ν : Measure ℝ) : Measure ℝ :=
  ENNReal.ofReal (1 - t) • μ + ENNReal.ofReal t • ν

lemma mix_prob {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (mix t μ ν) := by
  constructor
  rw [mix, Measure.add_apply, Measure.smul_apply, Measure.smul_apply,
    measure_univ, measure_univ, smul_eq_mul, smul_eq_mul, mul_one, mul_one,
    ← ENNReal.ofReal_add (sub_nonneg.mpr ht1) ht0, sub_add_cancel, ENNReal.ofReal_one]

lemma mix_diffuse {t : ℝ} {μ ν : Measure ℝ} [NullSingletonClass μ] [NullSingletonClass ν] :
    NullSingletonClass (mix t μ ν) := by
  constructor
  intro x
  rw [mix, Measure.add_apply, Measure.smul_apply, Measure.smul_apply,
    measure_singleton, measure_singleton, smul_zero, smul_zero, add_zero]

lemma mix_ae {t : ℝ} {μ ν : Measure ℝ} {p : ℝ → Prop}
    (hμ : ∀ᵐ x ∂μ, p x) (hν : ∀ᵐ x ∂ν, p x) : ∀ᵐ x ∂mix t μ ν, p x := by
  rw [ae_iff] at hμ hν ⊢
  rw [mix, Measure.add_apply, Measure.smul_apply, Measure.smul_apply, hμ, hν,
    smul_zero, smul_zero, add_zero]

lemma mix_integrable {t : ℝ} {μ ν : Measure ℝ} {f : ℝ → ℝ}
    (hμ : Integrable f μ) (hν : Integrable f ν) : Integrable f (mix t μ ν) :=
  (hμ.smul_measure ENNReal.ofReal_ne_top).add_measure (hν.smul_measure ENNReal.ofReal_ne_top)

lemma mix_integral {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) {μ ν : Measure ℝ} {f : ℝ → ℝ}
    (hμ : Integrable f μ) (hν : Integrable f ν) :
    (∫ x, f x ∂mix t μ ν) = (1 - t) * (∫ x, f x ∂μ) + t * (∫ x, f x ∂ν) := by
  rw [mix, integral_add_measure (hμ.smul_measure ENNReal.ofReal_ne_top)
      (hν.smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure, integral_smul_measure,
    ENNReal.toReal_ofReal (sub_nonneg.mpr ht1), ENNReal.toReal_ofReal ht0,
    smul_eq_mul, smul_eq_mul]

lemma emb_log_d_integrable {a b : ℝ} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hsupp : ∀ᵐ x ∂μ, x ∈ Set.Icc a b) :
    Integrable (fun z : ℂ => log (LogKernel.d z)) (emb μ) := by
  have hm : Measurable (fun z : ℂ => log (LogKernel.d z)) := by unfold LogKernel.d; fun_prop
  rw [emb, integrable_map_measure hm.aestronglyMeasurable Complex.measurable_ofReal.aemeasurable]
  let M := max |a| |b|
  refine (integrable_const (log (1 + M ^ 2))).mono' (hm.comp Complex.measurable_ofReal).aestronglyMeasurable ?_
  filter_upwards [hsupp] with x hx
  have hxM : |x| ≤ M := by
    rw [abs_le]
    have ha : -M ≤ a := by linarith [neg_abs_le a, le_max_left |a| |b|]
    have hb : b ≤ M := (le_abs_self b).trans (le_max_right |a| |b|)
    exact ⟨ha.trans hx.1, hx.2.trans hb⟩
  have h1 : 1 ≤ LogKernel.d (x : ℂ) := le_add_of_nonneg_right (sq_nonneg _)
  have h2 : LogKernel.d (x : ℂ) ≤ 1 + M ^ 2 := by
    unfold LogKernel.d
    rw [Complex.norm_real, Real.norm_eq_abs]
    have hsq : |x| ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ (abs_nonneg x) hxM 2
    linarith
  rw [Function.comp_apply, Real.norm_eq_abs, abs_of_nonneg (log_nonneg h1)]
  exact log_le_log (LogKernel.dp _) h2

theorem mix_feasibleP {a b : ℝ} {S : ι → Finset ℂ} {ell : ι → ℝ} {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) {μ ν : Measure ℝ}
    (hμ : FeasibleP a b S ell μ) (hν : FeasibleP a b S ell ν) :
    FeasibleP a b S ell (mix t μ ν) := by
  have := hμ.1; have := hν.1
  refine ⟨mix_prob ht0 ht1, mix_ae hμ.2.1 hν.2.1, fun i => ?_⟩
  obtain ⟨hz1, hi1, hp1⟩ := hμ.2.2 i
  obtain ⟨hz2, hi2, hp2⟩ := hν.2.2 i
  refine ⟨mix_ae hz1 hz2, mix_integrable hi1 hi2, ?_⟩
  rw [mix_integral ht0 ht1 hi1 hi2]
  exact add_nonneg (mul_nonneg (sub_nonneg.mpr ht1) hp1) (mul_nonneg ht0 hp2)

theorem convex_energy {a b : ℝ} {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [NullSingletonClass μ] [NullSingletonClass ν]
    (hsμ : ∀ᵐ x ∂μ, x ∈ Set.Icc a b) (hsν : ∀ᵐ x ∂ν, x ∈ Set.Icc a b)
    (hfμ : TraceGood.finiteLog μ) (hfν : TraceGood.finiteLog ν) :
    TraceGood.finiteLog (mix t μ ν) ∧
    0 ≤ LogKernel.gap (emb μ) (emb ν) ∧
    TraceEmbedding.energy (mix t μ ν) =
      (1 - t) * TraceEmbedding.energy μ + t * TraceEmbedding.energy ν +
      t * (1 - t) * LogKernel.gap (emb μ) (emb ν) := by
  have := mix_prob ht0 ht1 (μ := μ) (ν := ν)
  have hd1 := emb_log_d_integrable hsμ
  have hd2 := emb_log_d_integrable hsν
  have hg1 := emb_good hfμ
  have hg2 := emb_good hfν
  have hcross := LogKernel.cross_good (emb μ) (emb ν) hd1 hd2 hg1 hg2
  have hcross' := (LogMixture.exchange hcross).1
  have hcross_eq := (LogMixture.exchange hcross).2
  have hmass : (emb μ).real Set.univ = (emb ν).real Set.univ := by simp
  have hgap_nn : 0 ≤ LogKernel.gap (emb μ) (emb ν) := by
    unfold LogKernel.gap
    linarith [LogKernel.conditional_negative (emb μ) (emb ν) hd1 hd2 hg1 hg2 hcross hmass]
  have hemb : emb (mix t μ ν) =
      ENNReal.ofReal (1 - t) • emb μ + ENNReal.ofReal t • emb ν := by
    rw [mix, emb, Measure.map_add _ _ Complex.measurable_ofReal,
      Measure.map_smul, Measure.map_smul]
    rfl
  let c1 := ENNReal.ofReal (1 - t)
  let c2 := ENNReal.ofReal t
  have hc1 : c1 ≠ ⊤ := ENNReal.ofReal_ne_top
  have hc2 : c2 ≠ ⊤ := ENNReal.ofReal_ne_top
  have h11 : Integrable (fun u : ℂ × ℂ => log ‖u.1 - u.2‖) ((c1 • emb μ).prod (c1 • emb μ)) := by
    rw [Measure.prod_smul_left, Measure.prod_smul_right]
    exact (hg1.smul_measure hc1).smul_measure hc1
  have h12 : Integrable (fun u : ℂ × ℂ => log ‖u.1 - u.2‖) ((c1 • emb μ).prod (c2 • emb ν)) := by
    rw [Measure.prod_smul_left, Measure.prod_smul_right]
    exact (hcross.smul_measure hc2).smul_measure hc1
  have h21 : Integrable (fun u : ℂ × ℂ => log ‖u.1 - u.2‖) ((c2 • emb ν).prod (c1 • emb μ)) := by
    rw [Measure.prod_smul_left, Measure.prod_smul_right]
    exact (hcross'.smul_measure hc1).smul_measure hc2
  have h22 : Integrable (fun u : ℂ × ℂ => log ‖u.1 - u.2‖) ((c2 • emb ν).prod (c2 • emb ν)) := by
    rw [Measure.prod_smul_left, Measure.prod_smul_right]
    exact (hg2.smul_measure hc2).smul_measure hc2
  have hprod : (emb (mix t μ ν)).prod (emb (mix t μ ν)) =
      ((c1 • emb μ).prod (c1 • emb μ) + (c1 • emb μ).prod (c2 • emb ν)) +
      ((c2 • emb ν).prod (c1 • emb μ) + (c2 • emb ν).prod (c2 • emb ν)) := by
    rw [hemb, Measure.add_prod, Measure.prod_add, Measure.prod_add]
  have hmix_good : LogKernel.good (emb (mix t μ ν)) (emb (mix t μ ν)) := by
    unfold LogKernel.good
    rw [hprod]
    exact (h11.add_measure h12).add_measure (h21.add_measure h22)
  refine ⟨TraceUniqueness.unembed hmix_good, hgap_nn, ?_⟩
  rw [← emb_energy (mix t μ ν), ← emb_energy μ, ← emb_energy ν]
  unfold LogKernel.gap LogKernel.energy
  rw [hprod, integral_add_measure (h11.add_measure h12) (h21.add_measure h22),
    integral_add_measure h11 h12, integral_add_measure h21 h22,
    Measure.prod_smul_left, Measure.prod_smul_right,
    Measure.prod_smul_left, Measure.prod_smul_right,
    Measure.prod_smul_left, Measure.prod_smul_right,
    Measure.prod_smul_left, Measure.prod_smul_right]
  simp only [integral_smul_measure, smul_eq_mul, c1, c2,
    ENNReal.toReal_ofReal (sub_nonneg.mpr ht1), ENNReal.toReal_ofReal ht0]
  unfold LogKernel.energy at hcross_eq
  rw [hcross_eq]
  ring

theorem mix_feasibleK {a b : ℝ} {S : ι → Finset ℂ} {ell : ι → ℝ} {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) {μ ν : Measure ℝ}
    (hμ : FeasibleK a b S ell μ) (hν : FeasibleK a b S ell ν) :
    FeasibleK a b S ell (mix t μ ν) := by
  have := hμ.1.1; have := hν.1.1
  have := hμ.2.1; have := hν.2.1
  obtain ⟨hfl, hgap, hen⟩ := convex_energy ht0 ht1 hμ.1.2.1 hν.1.2.1 hμ.2.2.1 hν.2.2.1
  refine ⟨mix_feasibleP ht0 ht1 hμ.1 hν.1, mix_diffuse, hfl, ?_⟩
  rw [hen]
  have h1 : 0 ≤ (1 - t) * TraceEmbedding.energy μ :=
    mul_nonneg (sub_nonneg.mpr ht1) hμ.2.2.2
  have h2 : 0 ≤ t * TraceEmbedding.energy ν := mul_nonneg ht0 hν.2.2.2
  have h3 : 0 ≤ t * (1 - t) * LogKernel.gap (emb μ) (emb ν) :=
    mul_nonneg (mul_nonneg ht0 (sub_nonneg.mpr ht1)) hgap
  linarith

#print axioms mix_feasibleP
#print axioms convex_energy
#print axioms mix_feasibleK

end NeonInterval
end
