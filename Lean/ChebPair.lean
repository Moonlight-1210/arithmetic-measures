import ChebEmpirical
import ChebOrbit

/-!
Pair statistics of nonmonic irreducible integer polynomials. The exact
resultant and discriminant identities separate both leading-coefficient
terms. A bounded cutoff of the chordal kernel then supplies the common
weak-limit upper bound, also for the diagonal sequence.
-/
noncomputable section
open MeasureTheory Filter Polynomial TraceRoots TraceNormalize ChebEmpirical
open Real SmithEnergy TraceRepulsion
open scoped Classical ENNReal Topology
namespace ChebPair

variable {R S : P}

/-- The nonmonic discriminant correction, including the term of size 1/d. -/
theorem discr_eq (hR : Factor R) :
    log |(R.discr : ℝ)| / (R.natDegree : ℝ)^2 =
      pair R R + 2 * (logLead R / R.natDegree) - 2*logLead R/(R.natDegree : ℝ)^2 := by
  have hd := ChebOrbit.pos hR
  rw [ChebOrbit.log_discr hR, pair]
  field_simp
  ring

theorem discr (hR : Factor R) :
    0 ≤ log |(R.discr : ℝ)| / (R.natDegree : ℝ)^2 ∧
    log |(R.discr : ℝ)| / (R.natDegree : ℝ)^2 ≤
      pair R R + 2 * (logLead R / R.natDegree) := by
  refine ⟨div_nonneg (log_nonneg ?_) (sq_nonneg _), ?_⟩
  · exact_mod_cast Int.one_le_abs (ChebOrbit.discr_ne hR)
  rw [discr_eq hR]
  exact sub_le_self _ (div_nonneg (mul_nonneg (by norm_num)
    (TraceArcsine.lead_nonneg hR.irred.ne_zero)) (sq_nonneg _))

/-- Nonvanishing and the logarithmic product formula before normalization. -/
lemma resultant_log (hR : Factor R) (hS : Factor S) (hne : R ≠ S) :
    Polynomial.resultant R S R.natDegree S.natDegree ≠ 0 ∧
    log |((Polynomial.resultant R S R.natDegree S.natDegree : ℤ) : ℝ)| =
      S.natDegree * logLead R + R.natDegree * logLead S +
        ∑ z ∈ rootsOf R, ∑ w ∈ rootsOf S, log ‖z-w‖ := by
  have hd := hR.disjoint hS hne
  have he (z : ℂ) (hz : z ∈ rootsOf R) :=
    log_eval hS.irred.ne_zero hS.simple z (Finset.disjoint_left.mp hd hz)
  let T := (R.aroots ℂ).map (fun z => aeval z S)
  have hT : 0 ∉ T := by
    intro h
    obtain ⟨z, hz, heq⟩ := Multiset.mem_map.mp h
    exact (he z (by simpa [rootsOf] using hz)).1 heq
  let φ := algebraMap ℤ ℂ
  have hr := resultant_eq_prod_eval (R.map φ) (S.map φ) S.natDegree natDegree_map_le
    (IsAlgClosed.splits _)
  rw [natDegree_map_eq_of_injective (FaithfulSMul.algebraMap_injective ℤ ℂ),
    resultant_map_map, leadingCoeff_map_of_injective (FaithfulSMul.algebraMap_injective ℤ ℂ)] at hr
  unfold φ at hr
  simp only [eval_map_algebraMap] at hr
  have hprod : ((Polynomial.resultant R S R.natDegree S.natDegree : ℤ) : ℂ) =
      (R.leadingCoeff : ℂ)^S.natDegree * T.prod := hr
  have hlead := pow_ne_zero S.natDegree (lc_ne hR.irred.ne_zero)
  have hp := Multiset.prod_ne_zero hT
  constructor
  · apply (Int.cast_ne_zero (α:=ℂ)).mp
    rw [hprod]
    exact mul_ne_zero hlead hp
  have hsum : log ‖T.prod‖ = ∑ z ∈ rootsOf R, log ‖aeval z S‖ := by
    rw [multilog T hT, sum_roots hR.simple, Multiset.map_map]
    rfl
  have hval := Finset.sum_congr (s₁ := rootsOf R) rfl fun z hz => (he z hz).2
  rw [← Complex.norm_intCast, hprod, norm_mul, log_mul (norm_ne_zero_iff.mpr hlead)
    (norm_ne_zero_iff.mpr hp), norm_pow, log_pow, hsum, hval, Finset.sum_add_distrib,
    Finset.sum_const, nsmul_eq_mul, count_roots hR.simple, add_assoc]
  rfl

theorem resultant (hR : Factor R) (hS : Factor S) (hne : R ≠ S) :
    0 ≤ log |((Polynomial.resultant R S R.natDegree S.natDegree : ℤ) : ℝ)| /
      ((R.natDegree:ℝ) * S.natDegree) ∧
    log |((Polynomial.resultant R S R.natDegree S.natDegree : ℤ) : ℝ)| /
      ((R.natDegree:ℝ) * S.natDegree) =
      pair R S + logLead R / R.natDegree + logLead S / S.natDegree := by
  obtain ⟨hn, he⟩ := resultant_log hR hS hne
  have hd := ChebOrbit.pos hR
  have he' := ChebOrbit.pos hS
  refine ⟨div_nonneg (log_nonneg ?_) (by positivity), ?_⟩
  · exact_mod_cast Int.one_le_abs hn
  rw [he, pair]
  field_simp
  ring

lemma pair_int (hR : Factor R) (hS : Factor S) :
    Integrable (fun p : ℝ×ℝ => log |p.1-p.2|)
      ((law R hR : Measure ℝ).prod (law S hS : Measure ℝ)) := by
  have hm : Measurable (fun p : ℝ×ℝ => log |p.1-p.2|) := by fun_prop
  exact (integrable_prod_iff hm.aestronglyMeasurable).mpr
    ⟨Eventually.of_forall fun _ => law_integrable hS _,law_integrable hR _⟩

lemma law_sum (hR : Factor R) (f : ℝ → ℝ) :
    (∫ x : ℝ, f x ∂(law R hR : Measure ℝ)) = (∑ z ∈ rootsOf R, f z.re) / R.natDegree := by
  rw [law_integral hR,sum_roots hR.simple]

theorem pair_integral (hR : Factor R) (hS : Factor S)
    (hallR : ∀ z ∈ R.aroots ℂ, z = (z.re:ℂ) ∧ z.re ∈ Set.Icc (0:ℝ) 1)
    (hallS : ∀ z ∈ S.aroots ℂ, z = (z.re:ℂ) ∧ z.re ∈ Set.Icc (0:ℝ) 1) :
    (∫ p : ℝ×ℝ, log |p.1-p.2| ∂(law R hR : Measure ℝ).prod (law S hS : Measure ℝ)) =
      pair R S := by
  rw [integral_prod _ (pair_int hR hS),law_sum hR,pair]
  simp_rw [law_sum hS]
  rw [← Finset.sum_div,div_div,mul_comm (S.natDegree : ℝ)]
  congr 1
  refine Finset.sum_congr rfl fun z hz => Finset.sum_congr rfl fun w hw => ?_
  have h₁ := (hallR z (by simpa [rootsOf] using hz)).1
  have h₂ := (hallS w (by simpa [rootsOf] using hw)).1
  rw [show z - w = ((z.re-w.re:ℝ) : ℂ) by rw [Complex.ofReal_sub,←h₁,←h₂],
    Complex.norm_real,Real.norm_eq_abs]

theorem pair_cut (hR : Factor R) (hS : Factor S)
    (hallR : ∀ z ∈ R.aroots ℂ, z = (z.re:ℂ) ∧ z.re ∈ Set.Icc (0:ℝ) 1)
    (hallS : ∀ z ∈ S.aroots ℂ, z = (z.re:ℂ) ∧ z.re ∈ Set.Icc (0:ℝ) 1) (N : ℕ) :
    2 * pair R S + (∫ p, cut N p ∂(law R hR : Measure ℝ).prod (law S hS : Measure ℝ)) ≤
      (∫ x, a x ∂(law R hR : Measure ℝ)) + (∫ x, a x ∂(law S hS : Measure ℝ)) := by
  have h₁ := (law_integrable hR a).comp_fst (law S hS : Measure ℝ)
  have h₂ := (law_integrable hS a).comp_snd (law R hR : Measure ℝ)
  have h₃ := pair_int hR hS
  have hi : Integrable L ((law R hR : Measure ℝ).prod (law S hS : Measure ℝ)) :=
    (h₁.add h₂).sub (h₃.const_mul 2)
  have hc : Integrable (cut N) ((law R hR : Measure ℝ).prod (law S hS : Measure ℝ)) :=
    (integrable_prod_iff (cut_cont N).aestronglyMeasurable).mpr
      ⟨Eventually.of_forall fun _ => law_integrable hS _,law_integrable hR _⟩
  have h := integral_mono hc hi (cut_le N)
  unfold L at h
  rw [integral_sub (by exact h₁.add h₂) (h₃.const_mul 2),integral_const_mul,
    integral_add h₁ h₂,integral_fun_fst a,integral_fun_snd a,probReal_univ,one_smul,
    probReal_univ,one_smul,pair_integral hR hS hallR hallS] at h
  linarith

/-- Upper semicontinuity along two empirical sequences. The measures can
overlap at finite stages, and degree growth is not an input. -/
theorem upper {R S : ℕ → P} {μ : ProbabilityMeasure ℝ} [NullSingletonClass (μ : Measure ℝ)]
    (hR : ∀ n, Factor (R n)) (hS : ∀ n, Factor (S n))
    (hallR : ∀ n, ∀ z ∈ (R n).aroots ℂ, z = (z.re:ℂ) ∧ z.re ∈ Set.Icc (0:ℝ) 1)
    (hallS : ∀ n, ∀ z ∈ (S n).aroots ℂ, z = (z.re:ℂ) ∧ z.re ∈ Set.Icc (0:ℝ) 1)
    (hwR : Tendsto (fun n => law (R n) (hR n)) atTop (𝓝 μ))
    (hwS : Tendsto (fun n => law (S n) (hS n)) atTop (𝓝 μ))
    (hA_R : Tendsto (fun n => ∫ x, a x ∂(law (R n) (hR n) : Measure ℝ)) atTop
      (𝓝 (∫ x, a x ∂(μ : Measure ℝ))))
    (hA_S : Tendsto (fun n => ∫ x, a x ∂(law (S n) (hS n) : Measure ℝ)) atTop
      (𝓝 (∫ x, a x ∂(μ : Measure ℝ))))
    (ha : Integrable a (μ : Measure ℝ)) (hl : TraceGood.finiteLog (μ : Measure ℝ))
    {b : ℝ} (hb : TraceEmbedding.energy (μ : Measure ℝ) < b) :
    ∀ᶠ n in atTop, pair (R n) (S n) < b := by
  obtain ⟨N,hN⟩ := ((cut_integral_limit ha hl).eventually
    (lt_mem_nhds (show 2 * (∫ x, a x ∂(μ : Measure ℝ)) - 2 * b <
      2 * (∫ x, a x ∂(μ : Measure ℝ)) - 2 * TraceEmbedding.energy (μ : Measure ℝ)
      by linarith))).exists
  have h : (∫ x, a x ∂(μ : Measure ℝ)) + (∫ x, a x ∂(μ : Measure ℝ)) -
      (∫ p, cut N p ∂(μ : Measure ℝ).prod (μ : Measure ℝ)) < 2 * b := by
    linarith
  filter_upwards [((hA_R.add hA_S).sub (weak_cut hwR hwS N)).eventually
    (gt_mem_nhds h)] with n hn
  linarith [pair_cut (hR n) (hS n) (hallR n) (hallS n) N]

#print axioms ChebPair.discr_eq
#print axioms ChebPair.discr
#print axioms ChebPair.resultant_log
#print axioms ChebPair.resultant
#print axioms ChebPair.upper
end ChebPair

