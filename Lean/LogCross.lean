import LogKernel

/-!
Finite cross energy follows from the two finite self energies. To avoid a
circular appeal to conditional negativity, the proof estimates each finite
Gram sum before applying Fatou's lemma to the mixed integrals.
-/
noncomputable section
open MeasureTheory Real Filter Finset
open scoped Topology ENNReal Classical
namespace LogKernel

variable (μ ν : Measure ℂ) [IsFiniteMeasure μ] [IsFiniteMeasure ν]

lemma cross_part (n : ℕ) : 2*part μ ν n ≤ part μ μ n + part ν ν n := by
  unfold part
  rw [Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [← mul_div_assoc,← add_div]
  have hh : 0 ≤ moment μ μ (j+1) + moment ν ν (j+1) - 2*moment μ ν (j+1) := by
    rw [diff_moment]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  exact div_le_div_of_nonneg_right (sub_nonneg.mp hh) (by positivity)

lemma tail_moment (n : ℕ) :
    (∫⁻ p, ENNReal.ofReal (tail n p) ∂μ.prod ν) = ENNReal.ofReal (part μ ν n) := by
  have hs (j : ℕ) := (pow_int μ ν (j+1)).div_const (j+1:ℝ)
  have hi : Integrable (tail n) (μ.prod ν) :=
    integrable_finsetSum (range n) (fun j _ => hs j)
  have he : (∫ p, tail n p ∂μ.prod ν) = part μ ν n := by
    unfold tail part moment
    rw [integral_finsetSum _ (fun j _ => hs j)]
    simp_rw [integral_div]
  rw [← he]
  exact (ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall (fun p =>
    Finset.sum_nonneg (fun i _ => div_nonneg (pow_nonneg (K_nn _ _) _) (by positivity))))).symm

theorem cross_good [NullSingletonClass μ] [NullSingletonClass ν]
    (hm : Integrable (fun x => log (d x)) μ)
    (hn : Integrable (fun x => log (d x)) ν) (hmm : good μ μ) (hnn : good ν ν) :
    good μ ν := by
  have h₁ := (cost_limit μ μ hm hm hmm).add (cost_limit ν ν hn hn hnn)
  let B := cost μ μ + cost ν ν + 1
  have hb : ∀ᶠ n in atTop, part μ ν n ≤ B/2 := by
    filter_upwards [h₁.eventually (gt_mem_nhds (show cost μ μ + cost ν ν < B
      from lt_add_one _))] with n hn'
    change part μ μ n + part ν ν n < B at hn'
    linarith [cross_part μ ν n]
  let f := fun n p => ENNReal.ofReal (tail n p)
  have hf (n : ℕ) : AEMeasurable (f n) (μ.prod ν) := by
    have hi : Integrable (tail n) (μ.prod ν) :=
      integrable_finsetSum (range n) (fun j _ => (pow_int μ ν (j+1)).div_const (j+1:ℝ))
    exact hi.aemeasurable.ennreal_ofReal
  have ha : (fun p => ENNReal.ofReal (lift p)) ≤ᵐ[μ.prod ν]
      (fun p => liminf (fun i => f i p) atTop) :=
    (diagonal μ ν).mono fun p hp => (ENNReal.tendsto_ofReal (tail_limit hp)).liminf_eq.ge
  have hu : (∫⁻ p, ENNReal.ofReal (lift p) ∂μ.prod ν) ≤ ENNReal.ofReal (B/2) := by
    refine (lintegral_mono_ae ha).trans ((lintegral_liminf_le' hf).trans ?_)
    refine liminf_le_of_frequently_le ?_
    apply Eventually.frequently
    filter_upwards [hb] with n hn'
    exact (tail_moment μ ν n).trans_le (ENNReal.ofReal_le_ofReal hn')
  have hi : Integrable lift (μ.prod ν) := by
    refine ⟨?_,(hasFiniteIntegral_iff_ofReal ?_).mpr
      (lt_of_le_of_lt hu ENNReal.ofReal_lt_top)⟩
    · apply Measurable.aestronglyMeasurable
      unfold lift d
      fun_prop
    exact (diagonal μ ν).mono fun p hp => (norm_nonneg _).trans (tail_dom hp 0)
  have hsum : Integrable (fun p : ℂ × ℂ => log (d p.1) + log (d p.2)) (μ.prod ν) :=
    (hm.comp_fst ν).add (hn.comp_snd μ)
  exact ((hsum.sub hi).div_const 2).congr (Eventually.of_forall (fun p => by
    change (log (d p.1)+log (d p.2)-lift p)/2 = log ‖p.1-p.2‖
    unfold lift
    ring))

#print axioms cross_good
end LogKernel
end

