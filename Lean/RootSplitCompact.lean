import RootSplitCircle
import Mathlib.MeasureTheory.Measure.Prokhorov

/-! Compactness of root measures and simultaneous extraction of every
coefficient. A countable family of moments metrizes compact subsets of
finite complex-plane measures. No metric on the ambient space is assumed. -/
noncomputable section
open MeasureTheory Filter Finset Real LogKernel
open scoped Topology Classical ENNReal NNReal

namespace RootSplit.Circle

abbrev Words := Σ k : ℕ, Fin k → Fin 6

def moments (ρ : FiniteMeasure ℂ) (w : Words) : ℝ :=
  ∫ x, mon w.2 x ∂(ρ : Measure ℂ)

lemma moments_continuous : Continuous moments := by
  apply continuous_pi
  intro w
  have hm : Continuous (mon w.2) :=
    continuous_finsetProd _ (fun j _ => vc (w.2 j))
  have hd (x y : ℂ) : dist (mon w.2 x) (mon w.2 y) ≤ 2 := by
    rw [dist_eq_norm]
    refine (norm_sub_le _ _).trans ?_
    rw [Real.norm_eq_abs,Real.norm_eq_abs]
    linarith [mon_bound w.2 x, mon_bound w.2 y]
  exact FiniteMeasure.continuous_integral_boundedContinuousFunction
    (BoundedContinuousFunction.mkOfBound ⟨mon w.2,hm⟩ 2 hd)

lemma moments_injective : Function.Injective moments := by
  intro ρ σ he
  apply FiniteMeasure.toMeasure_injective
  apply (emb_meas.measurableEmbedding emb_inj).map_injective
  apply cube_ext
  intro n w
  simp only [ContinuousMap.one_apply,one_mul]
  rw [integral_map emb_meas.aemeasurable (word w).continuous.aestronglyMeasurable,
    integral_map emb_meas.aemeasurable (word w).continuous.aestronglyMeasurable]
  exact congrFun he ⟨n,w⟩

lemma weak_subsequence {s : Set (FiniteMeasure ℂ)} (hs : IsCompact s)
    {ν : ℕ → FiniteMeasure ℂ} (hν : ∀ n, ν n ∈ s) :
    ∃ ρ : FiniteMeasure ℂ, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (ν ∘ φ) atTop (𝓝 ρ) := by
  let : CompactSpace s := isCompact_iff_compactSpace.mp hs
  have hc : Continuous (fun r : s => moments r.val) :=
    moments_continuous.comp continuous_subtype_val
  let : FirstCountableTopology s := (hc.isClosedEmbedding
    (moments_injective.comp Subtype.val_injective)).isEmbedding.firstCountableTopology
  obtain ⟨r,φ,hφ,hr⟩ := CompactSpace.tendsto_subseq (fun n => (⟨ν n,hν n⟩ : s))
  exact ⟨r.val,φ,hφ,(continuous_subtype_val.tendsto r).comp hr⟩

variable {ι : Type*} {S : ι → Finset ℂ} {a : ℕ → ι → ℝ} {H : ι → ℝ} {C : ℝ}

lemma local_countable (hf : ∀ L : ℝ, {i | H i ≤ L}.Finite) : Countable ι := by
  apply Set.countable_univ_iff.mp
  apply (Set.countable_iUnion (fun n : ℕ => (hf n).countable)).mono
  intro i _
  obtain ⟨n,hn⟩ := exists_nat_gt (H i)
  exact Set.mem_iUnion.mpr ⟨n,hn.le⟩

lemma extract_coefficients (hn : ∀ n i, 0 ≤ a n i)
    (hm : ∀ i, 1 ≤ degree (centers S) i) (hc : ∀ i, degree (centers S) i ≤ H i)
    (hf : ∀ L : ℝ, {i | H i ≤ L}.Finite)
    (hb : ∀ n (t : Finset ι), ∑ i ∈ t, a n i * H i ≤ C) :
    ∃ (φ : ℕ → ℕ) (β : ι → ℝ), StrictMono φ ∧ Budget (a ∘ φ) β (degree (centers S)) H C := by
  let := local_countable hf
  let s : Set (ι → ℝ) := Set.univ.pi fun _ => Set.Icc 0 C
  have hs : IsCompact s := isCompact_univ_pi (fun _ => isCompact_Icc)
  have ha (n : ℕ) : a n ∈ s := by
    refine Set.mem_pi.mpr fun i _ => ⟨hn n i,?_⟩
    refine (le_mul_of_one_le_right (hn n i) ((hm i).trans (hc i))).trans ?_
    simpa only [sum_singleton] using hb n {i}
  obtain ⟨β,_,φ,hφ,hβ⟩ := hs.tendsto_subseq ha
  exact ⟨φ,β,hφ,fun n => hn (φ n),hm,hc,hf,fun n => hb (φ n),tendsto_pi_nhds.mp hβ⟩

lemma center_tail (S : ι → Finset ℂ) (i : ι) (L : ℝ) :
    L * (centers S i : Measure ℂ).real (Metric.closedBall 0 (exp L))ᶜ ≤
      ∑ z ∈ S i, log⁺ ‖z‖ := by
  let K := Metric.closedBall (0:ℂ) (exp L)
  change L * (∑ z ∈ S i, Measure.dirac z).real Kᶜ ≤ _
  rw [measureReal_def, Measure.finsetSum_apply, ENNReal.toReal_sum
    (fun z _ => measure_ne_top (Measure.dirac z) _),Finset.mul_sum]
  refine sum_le_sum fun z _ => ?_
  rw [Measure.dirac_apply' z (Metric.isClosed_closedBall.measurableSet.compl)]
  by_cases hz : z ∈ Kᶜ
  · rw [Set.indicator_of_mem hz, Pi.one_apply, ENNReal.toReal_one, mul_one,
      posLog_eq_log_max_one (norm_nonneg _)]
    have h : exp L < ‖z‖ := by
      simpa [K, Metric.mem_closedBall,dist_zero_right] using hz
    exact (Real.le_log_iff_exp_le (by positivity)).mpr (h.le.trans (le_max_right _ _))
  · rw [Set.indicator_of_notMem hz,ENNReal.toReal_zero,mul_zero]
    exact posLog_nonneg

#print axioms weak_subsequence
#print axioms extract_coefficients
#print axioms center_tail

variable {β : ι → ℝ}

lemma roots_tight (B : Budget a β (degree (centers S)) H C)
    (hlog : ∀ i, (∑ z ∈ S i, log⁺ ‖z‖) ≤ H i) (n : ℕ) {L : ℝ} (hL : 0 < L) :
    B.whole n (Metric.closedBall 0 (exp L))ᶜ ≤ (C / L).toNNReal := by
  let s := (Metric.closedBall (0:ℂ) (exp L))ᶜ
  change (roots (centers S) (a n) s).toNNReal ≤ _
  rw [roots_apply (B.nonneg n) (B.row_summable n) Metric.isClosed_closedBall.measurableSet.compl]
  apply Real.toNNReal_le_toNNReal
  have hs : Summable fun i => a n i * (centers S i : Measure ℂ).real s :=
    (B.row_summable n).of_nonneg_of_le
      (fun i => mul_nonneg (B.nonneg n i) measureReal_nonneg)
      (fun i => mul_le_mul_of_nonneg_left (measureReal_mono (Set.subset_univ _)) (B.nonneg n i))
  apply hs.tsum_le_of_sum_le
  intro t
  rw [le_div_iff₀ hL,sum_mul]
  refine le_trans (sum_le_sum fun i _ => ?_) (B.bound n t)
  rw [mul_assoc,mul_comm _ L]
  exact mul_le_mul_of_nonneg_left ((center_tail S i L).trans (hlog i)) (B.nonneg n i)

lemma roots_mass (B : Budget a β (degree (centers S)) H C) (n : ℕ) :
    (B.whole n).mass ≤ C.toNNReal := by
  change (roots (centers S) (a n) Set.univ).toNNReal ≤ _
  rw [roots_apply (B.nonneg n) (B.row_summable n) MeasurableSet.univ]
  apply Real.toNNReal_le_toNNReal
  apply (B.row_summable n).tsum_le_of_sum_le
  intro t
  exact (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (B.cost i) (B.nonneg n i)).trans
    (B.bound n t)

lemma roots_subsequence (B : Budget a β (degree (centers S)) H C)
    (hlog : ∀ i, (∑ z ∈ S i, log⁺ ‖z‖) ≤ H i) :
    ∃ ρ : FiniteMeasure ℂ, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (B.whole ∘ φ) atTop (𝓝 ρ) := by
  let u (k : ℕ) := (C / (k+1:ℝ)).toNNReal
  let K (k : ℕ) := Metric.closedBall (0:ℂ) (exp (k+1))
  have hu : Tendsto u atTop (𝓝 0) := by
    have ht := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)).const_mul C
    simpa only [u,mul_zero,← mul_div_assoc,mul_one,Real.toNNReal_zero] using
      tendsto_real_toNNReal ht
  have hc := isCompact_setOfPred_finiteMeasure_mass_le_compl_isCompact_le C.toNNReal hu
    (K:=K) (fun _ => isCompact_closedBall _ _) (Or.inl inferInstance)
  exact weak_subsequence hc (fun n => ⟨roots_mass B n, fun k => roots_tight B hlog n
    (show 0 < (k+1:ℝ) by positivity)⟩)

/-- Extraction of the common subsequence. Both the selected roots and
the retained coefficients converge on the same strictly increasing indices. -/
theorem extract (hn : ∀ n i, 0 ≤ a n i)
    (hm : ∀ i, 1 ≤ degree (centers S) i) (hc : ∀ i, degree (centers S) i ≤ H i)
    (hf : ∀ L : ℝ, {i | H i ≤ L}.Finite)
    (hb : ∀ n (t : Finset ι), ∑ i ∈ t, a n i * H i ≤ C)
    (hlog : ∀ i, (∑ z ∈ S i, log⁺ ‖z‖) ≤ H i) :
    ∃ (φ : ℕ → ℕ) (β : ι → ℝ) (ρ : FiniteMeasure ℂ)
      (B : Budget (a ∘ φ) β (degree (centers S)) H C),
      StrictMono φ ∧ Tendsto B.whole atTop (𝓝 ρ) := by
  obtain ⟨φ,β,hφ,B⟩ := extract_coefficients hn hm hc hf hb
  obtain ⟨ρ,ψ,hψ,hρ⟩ := roots_subsequence B hlog
  have B' : Budget (a ∘ φ ∘ ψ) β (degree (centers S)) H C :=
    ⟨fun n => B.nonneg (ψ n),hm,hc,hf,fun n => B.bound (ψ n),
      fun i => (B.point i).comp hψ.tendsto_atTop⟩
  exact ⟨φ ∘ ψ,β,ρ,B',hφ.comp hψ,hρ⟩

#print axioms roots_tight
#print axioms roots_subsequence
#print axioms extract

end RootSplit.Circle
