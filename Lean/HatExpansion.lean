import HatBase

/-!
Power-series representation of interval log energy. The diagonal is
removed by diffuseness. The dominating series has sum -log |x-y|
almost everywhere and is integrable by finite mutual log energy.
-/
noncomputable section
open MeasureTheory Real Filter HatPositive ChebUnit TraceEmbedding
namespace HatSeries

variable {μ ν : Measure ℝ}

lemma ae_range [IsFiniteMeasure ν] [NullSingletonClass ν]
    (hμ : ∀ᵐ x ∂μ, x ∈ I) (hν : ∀ᵐ y ∂ν, y ∈ I) :
    ∀ᵐ p ∂μ.prod ν, 0 ≤ k p ∧ k p < 1 := by
  have hm : Measurable k := by unfold k; fun_prop
  rw [Measure.ae_prod_iff_ae_ae (show MeasurableSet {p | 0 ≤ k p ∧ k p < 1} from
    (measurableSet_le measurable_const hm).inter
    (measurableSet_lt hm measurable_const))]
  filter_upwards [hμ] with x hx
  have hn : ∀ᵐ y ∂ν, x ≠ y := by
    rw [ae_iff]
    simp
  filter_upwards [hν, hn] with y hy hne
  refine ⟨sub_nonneg.mpr (abs_le.mpr ⟨?_,?_⟩), sub_lt_self _ (abs_pos.mpr
    (sub_ne_zero.mpr hne))⟩
  · change -1 ≤ x-y
    linarith [hx.1,hy.2]
  · change x-y ≤ 1
    linarith [hx.2,hy.1]

def term (n : ℕ) (p : ℝ × ℝ) : ℝ := k p ^ (n+1) / (n+1:ℝ)

lemma point {p : ℝ × ℝ} (h : 0 ≤ k p ∧ k p < 1) :
    HasSum (fun n : ℕ => term n p) (-log |p.1-p.2|) := by
  have he := Real.hasSum_pow_div_log_of_abs_lt_one
    ((abs_of_nonneg h.1).trans_lt h.2)
  rwa [show 1 - k p = |p.1-p.2| by rw [k,sub_sub_cancel]] at he

theorem energy_series [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [NullSingletonClass ν]
    (hμ : ∀ᵐ x ∂μ, x ∈ I) (hν : ∀ᵐ y ∂ν, y ∈ I)
    (h : LogKernel.good (emb μ) (emb ν)) :
    HasSum (fun n : ℕ => avg μ ν (n+1) / (n+1:ℝ)) (-LogKernel.energy (emb μ) (emb ν)) := by
  have hf : Measurable (fun p : ℂ × ℂ => log ‖p.1-p.2‖) := by fun_prop
  have hm := Complex.measurable_ofReal
  rw [LogKernel.good,emb,emb,Measure.map_prod_map μ ν hm hm,
    integrable_map_measure hf.aestronglyMeasurable (hm.prodMap hm).aemeasurable] at h
  change Integrable (fun p : ℝ×ℝ => log ‖(p.1:ℂ)-(p.2:ℂ)‖) (μ.prod ν) at h
  simp only [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] at h
  rw [LogKernel.energy,emb,emb,Measure.map_prod_map μ ν hm hm,
    integral_map (hm.prodMap hm).aemeasurable hf.aestronglyMeasurable]
  change HasSum _ (-(∫ p : ℝ×ℝ, log ‖(p.1:ℂ)-(p.2:ℂ)‖ ∂μ.prod ν))
  simp only [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,← integral_neg]
  have hr := ae_range hμ hν
  have hs := hr.mono fun _ hp => point hp
  have ht (n : ℕ) : Continuous (term n) := by unfold term k; fun_prop
  have hb (n : ℕ) : ∀ᵐ p ∂μ.prod ν, ‖term n p‖ ≤ term n p := by
    filter_upwards [hr] with p hp
    exact (Real.norm_of_nonneg (div_nonneg (pow_nonneg hp.1 (n+1))
      (by positivity : 0 ≤ (n:ℝ)+1))).le
  have hi : Integrable (fun p => ∑' n, term n p) (μ.prod ν) :=
    h.neg.congr (hs.mono fun _ hp => hp.tsum_eq.symm)
  have he := hasSum_integral_of_dominated_convergence (F:=term)
    (f:=fun p => -log |p.1-p.2|) term (fun n => (ht n).aestronglyMeasurable)
    hb (hs.mono fun _ hp => hp.summable) hi hs
  simpa only [term, integral_div, avg] using he

theorem gap_series [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [NullSingletonClass μ] [NullSingletonClass ν]
    (hμ : ∀ᵐ x ∂μ, x ∈ I) (hν : ∀ᵐ y ∂ν, y ∈ I)
    (hi : TraceGood.finiteLog μ) (hj : TraceGood.finiteLog ν) :
    HasSum (fun n : ℕ => diff μ ν (n+1)/(n+1:ℝ)) (LogKernel.gap (emb μ) (emb ν)) := by
  have hm := ChebNegative.tail_int (ChebGood.first zero_lt_one hμ)
  have hn := ChebNegative.tail_int (ChebGood.first zero_lt_one hν)
  have hc := LogKernel.cross_good _ _ hm hn (emb_good hi) (emb_good hj)
  have ht := ((energy_series hμ hμ (emb_good hi)).add
    (energy_series hν hν (emb_good hj))).sub ((energy_series hμ hν hc).mul_left 2)
  simp only [← mul_div_assoc,← add_div,← sub_div] at ht
  rw [show LogKernel.gap (emb μ) (emb ν) = -LogKernel.energy (emb μ) (emb μ) +
    -LogKernel.energy (emb ν) (emb ν) - 2 * -LogKernel.energy (emb μ) (emb ν)
    by unfold LogKernel.gap; ring]
  exact ht

theorem expansion {H J : ℝ} (hμ : Feasible μ H) (hν : Feasible ν J) :
    HasSum (fun n : ℕ => diff μ ν (n+1)/(n+1:ℝ)) (LogKernel.gap (emb μ) (emb ν)) := by
  have := hμ.2.1
  have := hν.2.1
  obtain ⟨ha,hi,_⟩ := ChebEnergy.log_energy_bound hμ.positive.le hμ.2
  obtain ⟨hb,hj,_⟩ := ChebEnergy.log_energy_bound hν.positive.le hν.2
  exact gap_series hμ.ae hν.ae hi hj

#print axioms HatSeries.energy_series
#print axioms HatSeries.gap_series
#print axioms HatSeries.expansion
end HatSeries

