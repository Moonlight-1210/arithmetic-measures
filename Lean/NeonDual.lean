import NeonIntervalCore
import NeonMixture
import CompactOpt
import CompactShift
import Mathlib.MeasureTheory.Measure.Prokhorov

/-!
Strong duality (6), attainment of the constraint minimum `valP`,
weak compactness of `FeasibleK`, and attainment of the energy-constrained
minimum `valK` on a closed interval `[a, b]` of length `> 4`.
-/

noncomputable section
open MeasureTheory Filter Finset Real Set TraceEmbedding
open RootSplit.Circle LogKernel
open scoped Topology Classical ENNReal NNReal

namespace NeonInterval

variable {ι : Type*}

/-! ### Strong duality and attainment on [a, b] -/

def valP (a b : ℝ) (S : ι → Finset ℂ) (ell : ι → ℝ) (F : ℝ → ℝ) : ℝ :=
  sInf ((fun μ => ∫ x, F x ∂μ) '' {μ | FeasibleP a b S ell μ})

def valK (a b : ℝ) (S : ι → Finset ℂ) (ell : ι → ℝ) (F : ℝ → ℝ) : ℝ :=
  sInf ((fun μ => ∫ x, F x ∂μ) '' {μ | FeasibleK a b S ell μ})

lemma integrable_of_continuousOn {a b : ℝ} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hsupp : ∀ᵐ x ∂μ, x ∈ Set.Icc a b) {F : ℝ → ℝ} (hF : ContinuousOn F (Set.Icc a b)) :
    Integrable F μ := by
  have h1 : IntegrableOn F (Set.Icc a b) μ := hF.integrableOn_compact isCompact_Icc
  rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem hsupp] at h1

lemma bddBelow_P {a b : ℝ} (hab : 4 < b - a) (S : ι → Finset ℂ) (ell : ι → ℝ)
    {F : ℝ → ℝ} (hF : ContinuousOn F (Set.Icc a b)) :
    BddBelow ((fun μ => ∫ x, F x ∂μ) '' {μ | FeasibleP a b S ell μ}) := by
  have hne : (Set.Icc a b).Nonempty := ⟨a, le_rfl, by linarith⟩
  obtain ⟨x₀, _, hmin⟩ := isCompact_Icc.exists_isMinOn hne hF
  refine ⟨F x₀, ?_⟩
  rintro _ ⟨μ, hμ, rfl⟩
  have := hμ.1
  have hi := integrable_of_continuousOn hμ.2.1 hF
  calc F x₀ = ∫ _x, F x₀ ∂μ := by rw [integral_const, probReal_univ, one_smul]
    _ ≤ ∫ x, F x ∂μ := integral_mono_ae (integrable_const _) hi (hμ.2.1.mono fun x hx => hmin hx)

lemma bddBelow_K {a b : ℝ} (hab : 4 < b - a) (S : ι → Finset ℂ) (ell : ι → ℝ)
    {F : ℝ → ℝ} (hF : ContinuousOn F (Set.Icc a b)) :
    BddBelow ((fun μ => ∫ x, F x ∂μ) '' {μ | FeasibleK a b S ell μ}) :=
  (bddBelow_P hab S ell hF).mono (Set.image_mono fun _ h => h.1)

lemma valP_le_valK {a b : ℝ} (hab : 4 < b - a) (S : ι → Finset ℂ) (ell : ι → ℝ)
    (hell : ∀ i, 0 ≤ ell i) {F : ℝ → ℝ} (hF : ContinuousOn F (Set.Icc a b)) :
    valP a b S ell F ≤ valK a b S ell F :=
  csInf_le_csInf (bddBelow_P hab S ell hF)
    ⟨_, ⟨arcsine a b, arcsine_mem_K hab S ell hell, rfl⟩⟩
    (Set.image_mono fun _ h => h.1)

private def prodNorm (S : ι → Finset ℂ) (i : ι) (x : ℝ) : ℝ :=
  ∏ z ∈ S i, ‖(x : ℂ) - z‖

private lemma prodNorm_nonneg (S : ι → Finset ℂ) (i : ι) (x : ℝ) :
    0 ≤ prodNorm S i x :=
  Finset.prod_nonneg fun _ _ => norm_nonneg _

private lemma prodNorm_cont (S : ι → Finset ℂ) (i : ι) :
    Continuous (prodNorm S i) := by
  unfold prodNorm
  exact continuous_finsetProd _ fun _ _ => by fun_prop

private lemma prodNorm_pos_iff (S : ι → Finset ℂ) (i : ι) (x : ℝ) :
    0 < prodNorm S i x ↔ (x : ℂ) ∉ S i := by
  unfold prodNorm
  constructor
  · intro hp hx
    have h0 : (∏ z ∈ S i, ‖(x : ℂ) - z‖) = 0 :=
      Finset.prod_eq_zero hx (by simp)
    linarith
  · intro hx
    exact Finset.prod_pos fun z hz =>
      norm_pos_iff.mpr (sub_ne_zero.mpr fun h => hx (h ▸ hz))

private lemma log_prodNorm_eq (S : ι → Finset ℂ) (ell : ι → ℝ) (i : ι) (x : ℝ)
    (hx : (x : ℂ) ∉ S i) :
    ell i + log (prodNorm S i x) = RootSplit.Circle.potential S ell i (x : ℂ) := by
  unfold prodNorm RootSplit.Circle.potential
  rw [Real.log_prod fun z hz => norm_ne_zero_iff.mpr (sub_ne_zero.mpr fun (h : (x : ℂ) = z) => hx (h ▸ hz))]

private def truncTest {a b : ℝ} (S : ι → Finset ℂ) (ell : ι → ℝ)
    (p : ι × ℕ) : C(Set.Icc a b, ℝ) :=
  ⟨fun x => log (max (exp (-(p.2 : ℝ) - ell p.1)) (prodNorm S p.1 x.1)) + ell p.1,
    by
      have hp : ∀ x : Set.Icc a b,
          max (exp (-(p.2 : ℝ) - ell p.1)) (prodNorm S p.1 x.1) ≠ 0 :=
        fun x => (lt_max_of_lt_left (exp_pos _)).ne'
      exact ((continuous_const.max ((prodNorm_cont S p.1).comp continuous_subtype_val)).log hp).add
        continuous_const⟩

/-- Compact alternative for the interval system: for any real level `r`, either
there exists a feasible measure in `FeasibleP` with field expectation ≤ r, or
there exists a finite positive dual inequality strictly separating `r` from `F`. -/
theorem dual_alternative {a b : ℝ} (hab : 4 < b - a) (S : ι → Finset ℂ) (ell : ι → ℝ)
    {F : ℝ → ℝ} (hF : ContinuousOn F (Set.Icc a b)) (r : ℝ) :
    (∃ μ, FeasibleP a b S ell μ ∧ (∫ x, F x ∂μ) ≤ r) ∨
    (∃ (A : Finset ι) (w : ι → ℝ), (∀ i ∈ A, 0 < w i) ∧
      ∃ ε : ℝ, 0 < ε ∧
        ∀ x ∈ Set.Icc a b, (∀ i ∈ A, (x : ℂ) ∉ S i) →
          r + ε + ∑ i ∈ A, w i * potential S ell i (x : ℂ) ≤ F x) := by
  let J := Set.Icc a b
  have : Nonempty J := ⟨⟨a, le_rfl, by linarith⟩⟩
  let Fobj : C(J, ℝ) := ⟨fun x => r - F x.1,
    continuous_const.sub (hF.comp_continuous continuous_subtype_val fun x => x.2)⟩
  let f : ι × ℕ → C(J, ℝ) := truncTest (a := a) (b := b) S ell
  by_cases hng : CompactDual.NoGap f Fobj
  · left
    obtain ⟨ν, hFν, htests⟩ := CompactDual.simultaneous hng
    let μ : Measure ℝ := (ν : Measure J).map Subtype.val
    have : IsProbabilityMeasure μ :=
      Measure.isProbabilityMeasure_map continuous_subtype_val.measurable.aemeasurable
    have hsupp : ∀ᵐ x ∂μ, x ∈ Set.Icc a b :=
      (ae_map_iff continuous_subtype_val.measurable.aemeasurable measurableSet_Icc).mpr
        (Eventually.of_forall fun x => x.2)
    have hμ_F : (∫ x, F x ∂μ) ≤ r := by
      have hFint : Integrable (fun x : J => F x.1) (ν : Measure J) :=
        (hF.comp_continuous continuous_subtype_val fun x => x.2).integrable_of_hasCompactSupport
          (.of_compactSpace _)
      have h1 : 0 ≤ ∫ x : J, (r - F x.1) ∂(ν : Measure J) := hFν
      rw [integral_sub (integrable_const _) hFint, integral_const, probReal_univ, one_smul] at h1
      have h2 : (∫ x, F x ∂μ) = ∫ x : J, F x.1 ∂(ν : Measure J) := by
        have hm := (integrable_of_continuousOn hsupp hF).aestronglyMeasurable
        exact integral_map continuous_subtype_val.measurable.aemeasurable hm
      linarith
    refine ⟨μ, ⟨inferInstance, hsupp, fun i => ?_⟩, hμ_F⟩
    have hsh := CompactLog.shifted (μ := (ν : Measure J))
      (g := fun x : J => prodNorm S i x.1)
      ((prodNorm_cont S i).comp continuous_subtype_val)
      (fun x => prodNorm_nonneg S i x.1) (ell i)
      (fun n => htests (i, n))
    obtain ⟨hpos_ae, hint_log, hge⟩ := hsh
    have hz_J : ∀ᵐ x : J ∂(ν : Measure J), (x.1 : ℂ) ∉ S i :=
      hpos_ae.mono fun x hx => (prodNorm_pos_iff S i x.1).mp hx
    have hz_R : ∀ᵐ x : ℝ ∂μ, (x : ℂ) ∉ S i := by
      have hm : MeasurableSet {x : ℝ | (x : ℂ) ∉ S i} :=
        ((S i).finite_toSet.preimage Complex.ofReal_injective.injOn).measurableSet.compl
      exact (ae_map_iff continuous_subtype_val.measurable.aemeasurable hm).mpr hz_J
    have hmeas_pot : Measurable (fun x : ℝ => RootSplit.Circle.potential S ell i (x : ℂ)) := by
      unfold RootSplit.Circle.potential; fun_prop
    have heq_J : (fun x : J => ell i + log (prodNorm S i x.1)) =ᵐ[(ν : Measure J)]
        (fun x : J => potential S ell i (x.1 : ℂ)) :=
      hz_J.mono fun x hx => log_prodNorm_eq S ell i x.1 hx
    have hint_J : Integrable (fun x : J => potential S ell i (x.1 : ℂ)) (ν : Measure J) :=
      ((integrable_const _).add hint_log).congr heq_J
    have hint_R : Integrable (fun x : ℝ => potential S ell i (x : ℂ)) μ := by
      rw [integrable_map_measure hmeas_pot.aestronglyMeasurable
        continuous_subtype_val.measurable.aemeasurable]
      exact hint_J
    refine ⟨hz_R, hint_R, ?_⟩
    rw [integral_map continuous_subtype_val.measurable.aemeasurable hmeas_pot.aestronglyMeasurable]
    change 0 ≤ ∫ x : J, potential S ell i (x.1 : ℂ) ∂(ν : Measure J)
    rw [← integral_congr_ae heq_J, integral_add (integrable_const _) hint_log,
      integral_const, probReal_univ, one_smul]
    linarith
  · right
    unfold CompactDual.NoGap at hng
    push Not at hng
    obtain ⟨T, wt, hwt, hneg⟩ := hng
    let Gfun : J → ℝ := fun x => Fobj x + ∑ p ∈ T, wt p * f p x
    have hGcont : Continuous Gfun := by
      unfold Gfun
      exact Fobj.continuous.add (continuous_finsetSum T fun p _ =>
        continuous_const.mul (f p).continuous)
    obtain ⟨xmax, _, hmax⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hGcont.continuousOn
    have hGneg : Gfun xmax < 0 := hneg xmax
    let ε := -Gfun xmax
    have hε : 0 < ε := neg_pos.mpr hGneg
    let A : Finset ι := T.image Prod.fst
    let w : ι → ℝ := fun i => ∑ p ∈ T.filter (fun p => p.1 = i), wt p
    have hw_pos : ∀ i ∈ A, 0 < w i := by
      intro i hi
      obtain ⟨p, hpT, rfl⟩ := Finset.mem_image.mp hi
      exact Finset.sum_pos (fun q hq => hwt q (Finset.mem_filter.mp hq).1)
        ⟨p, Finset.mem_filter.mpr ⟨hpT, rfl⟩⟩
    refine ⟨A, w, hw_pos, ε, hε, ?_⟩
    intro x hx hroots
    have hle : Gfun ⟨x, hx⟩ ≤ -ε := by
      change Gfun ⟨x, hx⟩ ≤ -(-Gfun xmax)
      rw [neg_neg]
      exact hmax (Set.mem_univ _)
    have hsum_le : ∑ i ∈ A, w i * potential S ell i (x : ℂ) ≤
        ∑ p ∈ T, wt p * f p ⟨x, hx⟩ := by
      have hgroup : ∑ i ∈ A, w i * RootSplit.Circle.potential S ell i (x : ℂ) =
          ∑ p ∈ T, wt p * RootSplit.Circle.potential S ell p.1 (x : ℂ) := by
        unfold w A
        simp_rw [Finset.sum_mul]
        rw [← Finset.sum_fiberwise_of_maps_to (g := Prod.fst)
          (fun p hp => Finset.mem_image_of_mem Prod.fst hp)]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun p hp => by
          rw [(Finset.mem_filter.mp hp).2]
      rw [hgroup]
      refine Finset.sum_le_sum fun p hp => ?_
      have hiA : p.1 ∈ A := Finset.mem_image_of_mem Prod.fst hp
      have hnot : (x : ℂ) ∉ S p.1 := hroots p.1 hiA
      have hpos : 0 < prodNorm S p.1 x := (prodNorm_pos_iff S p.1 x).mpr hnot
      have hlog_le : potential S ell p.1 (x : ℂ) ≤ f p ⟨x, hx⟩ := by
        rw [← log_prodNorm_eq S ell p.1 x hnot]
        change ell p.1 + log (prodNorm S p.1 x) ≤
          log (max (exp (-(p.2 : ℝ) - ell p.1)) (prodNorm S p.1 x)) + ell p.1
        linarith [Real.log_le_log hpos (le_max_right (exp (-(p.2 : ℝ) - ell p.1)) (prodNorm S p.1 x))]
      exact mul_le_mul_of_nonneg_left hlog_le (hwt p hp).le
    change r - F x + ∑ p ∈ T, wt p * f p ⟨x, hx⟩ ≤ -ε at hle
    linarith

/-- Strong duality (6) for any level strictly below `valP`. -/
theorem strong_duality {a b : ℝ} (hab : 4 < b - a) (S : ι → Finset ℂ) (ell : ι → ℝ)
    {F : ℝ → ℝ} (hF : ContinuousOn F (Set.Icc a b))
    {r : ℝ} (hr : r < valP a b S ell F) :
    ∃ (A : Finset ι) (w : ι → ℝ), (∀ i ∈ A, 0 < w i) ∧
      ∀ x ∈ Set.Icc a b, (∀ i ∈ A, (x : ℂ) ∉ S i) →
        r + ∑ i ∈ A, w i * potential S ell i (x : ℂ) ≤ F x := by
  rcases dual_alternative hab S ell hF r with ⟨μ, hμ, hle⟩ | ⟨A, w, hw, ε, hε, hd⟩
  · have hge : valP a b S ell F ≤ ∫ x, F x ∂μ :=
      csInf_le (bddBelow_P hab S ell hF) ⟨μ, hμ, rfl⟩
    linarith
  · exact ⟨A, w, hw, fun x hx hroots => by linarith [hd x hx hroots]⟩

/-- Attainment of the constraint-only minimum `valP`. -/
theorem attains_P {a b : ℝ} (hab : 4 < b - a) (S : ι → Finset ℂ) (ell : ι → ℝ)
    (hell : ∀ i, 0 ≤ ell i) {F : ℝ → ℝ} (hF : ContinuousOn F (Set.Icc a b)) :
    ∃ μ, FeasibleP a b S ell μ ∧ (∫ x, F x ∂μ) = valP a b S ell F := by
  rcases dual_alternative hab S ell hF (valP a b S ell F) with
      ⟨μ, hμ, hle⟩ | ⟨A, w, hw, ε, hε, hd⟩
  · refine ⟨μ, hμ, le_antisymm hle (csInf_le (bddBelow_P hab S ell hF) ⟨μ, hμ, rfl⟩)⟩
  · exfalso
    have hge : valP a b S ell F + ε ≤ valP a b S ell F := by
      refine le_csInf ⟨_, ⟨arcsine a b, (arcsine_mem_K hab S ell hell).1, rfl⟩⟩ ?_
      rintro _ ⟨μ, hμ, rfl⟩
      have := hμ.1
      have hae_roots : ∀ᵐ (x : ℝ) ∂μ, ∀ i ∈ A, (x : ℂ) ∉ S i :=
        (eventually_all_finset A).mpr fun i _ => (hμ.2.2 i).1
      have hae : ∀ᵐ (x : ℝ) ∂μ,
          valP a b S ell F + ε + ∑ i ∈ A, w i * RootSplit.Circle.potential S ell i (x : ℂ) ≤ F x := by
        filter_upwards [hμ.2.1, hae_roots] with x hx hr
        exact hd x hx hr
      have hsum_int : Integrable (fun x : ℝ => ∑ i ∈ A, w i * potential S ell i (x : ℂ)) μ :=
        integrable_finsetSum A fun i _ => (hμ.2.2 i).2.1.const_mul (w i)
      have hmono := integral_mono_ae ((integrable_const (valP a b S ell F + ε)).add hsum_int)
        (integrable_of_continuousOn hμ.2.1 hF) hae
      dsimp only [Pi.add_apply] at hmono
      rw [integral_add (integrable_const _) hsum_int, integral_const, probReal_univ, one_smul,
        integral_finsetSum A fun i _ => (hμ.2.2 i).2.1.const_mul (w i)] at hmono
      simp_rw [integral_const_mul] at hmono
      have hnn : 0 ≤ ∑ i ∈ A, w i * ∫ x : ℝ, potential S ell i (x : ℂ) ∂μ :=
        Finset.sum_nonneg fun i hi => mul_nonneg (hw i hi).le (hμ.2.2 i).2.2
      linarith
    linarith

/-! ### Weak compactness of K and attainment of `valK` -/

lemma weak_limit_mem_K {a b : ℝ} (hab : 4 < b - a) (S : ι → Finset ℂ) (ell : ι → ℝ)
    {μs : ℕ → ProbabilityMeasure (Set.Icc a b)} {μ₀ : ProbabilityMeasure (Set.Icc a b)}
    (hlim : Tendsto μs atTop (𝓝 μ₀))
    (hK : ∀ n, FeasibleK a b S ell ((μs n : Measure (Set.Icc a b)).map Subtype.val)) :
    FeasibleK a b S ell ((μ₀ : Measure (Set.Icc a b)).map Subtype.val) := by
  let J := Set.Icc a b
  have : Nonempty J := ⟨⟨a, le_rfl, by linarith⟩⟩
  let μ : Measure ℝ := (μ₀ : Measure J).map Subtype.val
  have : IsProbabilityMeasure μ :=
    Measure.isProbabilityMeasure_map continuous_subtype_val.measurable.aemeasurable
  have hsupp : ∀ᵐ x ∂μ, x ∈ Set.Icc a b :=
    (ae_map_iff continuous_subtype_val.measurable.aemeasurable measurableSet_Icc).mpr
      (Eventually.of_forall fun x => x.2)
  have hP : FeasibleP a b S ell μ := by
    refine ⟨inferInstance, hsupp, fun i => ?_⟩
    have htests : ∀ n : ℕ, 0 ≤ ∫ x : J, truncTest (a := a) (b := b) S ell (i, n) x ∂(μ₀ : Measure J) := by
      intro n
      have ht := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hlim
        (BoundedContinuousFunction.mkOfCompact (truncTest (a := a) (b := b) S ell (i, n)))
      refine ge_of_tendsto ht (Eventually.of_forall fun k => ?_)
      have hk := (hK k).1.2.2 i
      have : IsProbabilityMeasure ((μs k : Measure J).map Subtype.val) :=
        Measure.isProbabilityMeasure_map continuous_subtype_val.measurable.aemeasurable
      have hmeas_pot : Measurable (fun x : ℝ => RootSplit.Circle.potential S ell i (x : ℂ)) := by
        unfold RootSplit.Circle.potential; fun_prop
      have hzJ : ∀ᵐ x : J ∂(μs k : Measure J), (x.1 : ℂ) ∉ S i := by
        have hm : MeasurableSet {x : ℝ | (x : ℂ) ∉ S i} :=
          ((S i).finite_toSet.preimage Complex.ofReal_injective.injOn).measurableSet.compl
        exact (ae_map_iff continuous_subtype_val.measurable.aemeasurable hm).mp hk.1
      have hintJ : Integrable (fun x : J => potential S ell i (x.1 : ℂ)) (μs k : Measure J) := by
        have h1 := hk.2.1
        rwa [integrable_map_measure hmeas_pot.aestronglyMeasurable
          continuous_subtype_val.measurable.aemeasurable] at h1
      have heq : (∫ x : J, potential S ell i (x.1 : ℂ) ∂(μs k : Measure J)) =
          ∫ x : ℝ, potential S ell i (x : ℂ) ∂((μs k : Measure J).map Subtype.val) :=
        (integral_map continuous_subtype_val.measurable.aemeasurable
          hmeas_pot.aestronglyMeasurable).symm
      have hint_f : Integrable (fun x : J => truncTest (a := a) (b := b) S ell (i, n) x)
          (μs k : Measure J) :=
        (truncTest (a := a) (b := b) S ell (i, n)).continuous.integrable_of_hasCompactSupport
          (.of_compactSpace _)
      have hmono := integral_mono_ae hintJ hint_f (hzJ.mono fun x hx => by
        dsimp only
        rw [← log_prodNorm_eq S ell i x.1 hx]
        change ell i + log (prodNorm S i x.1) ≤
          log (max (exp (-(n : ℝ) - ell i)) (prodNorm S i x.1)) + ell i
        have hpos : 0 < prodNorm S i x.1 := (prodNorm_pos_iff S i x.1).mpr hx
        linarith [Real.log_le_log hpos (le_max_right (exp (-(n : ℝ) - ell i)) (prodNorm S i x.1))])
      exact hk.2.2.trans (heq ▸ hmono)
    obtain ⟨hpos_ae, hint_log, hge⟩ := CompactLog.shifted (μ := (μ₀ : Measure J))
      (g := fun x : J => prodNorm S i x.1)
      ((prodNorm_cont S i).comp continuous_subtype_val)
      (fun x => prodNorm_nonneg S i x.1) (ell i) htests
    have hz_J : ∀ᵐ x : J ∂(μ₀ : Measure J), (x.1 : ℂ) ∉ S i :=
      hpos_ae.mono fun x hx => (prodNorm_pos_iff S i x.1).mp hx
    have hz_R : ∀ᵐ x : ℝ ∂μ, (x : ℂ) ∉ S i := by
      have hm : MeasurableSet {x : ℝ | (x : ℂ) ∉ S i} :=
        ((S i).finite_toSet.preimage Complex.ofReal_injective.injOn).measurableSet.compl
      exact (ae_map_iff continuous_subtype_val.measurable.aemeasurable hm).mpr hz_J
    have hmeas_pot : Measurable (fun x : ℝ => RootSplit.Circle.potential S ell i (x : ℂ)) := by
      unfold RootSplit.Circle.potential; fun_prop
    have heq_J : (fun x : J => ell i + log (prodNorm S i x.1)) =ᵐ[(μ₀ : Measure J)]
        (fun x : J => potential S ell i (x.1 : ℂ)) :=
      hz_J.mono fun x hx => log_prodNorm_eq S ell i x.1 hx
    have hint_J : Integrable (fun x : J => potential S ell i (x.1 : ℂ)) (μ₀ : Measure J) :=
      ((integrable_const _).add hint_log).congr heq_J
    have hint_R : Integrable (fun x : ℝ => potential S ell i (x : ℂ)) μ := by
      rw [integrable_map_measure hmeas_pot.aestronglyMeasurable
        continuous_subtype_val.measurable.aemeasurable]
      exact hint_J
    refine ⟨hz_R, hint_R, ?_⟩
    rw [integral_map continuous_subtype_val.measurable.aemeasurable hmeas_pot.aestronglyMeasurable]
    change 0 ≤ ∫ x : J, potential S ell i (x.1 : ℂ) ∂(μ₀ : Measure J)
    rw [← integral_congr_ae heq_J, integral_add (integrable_const _) hint_log,
      integral_const, probReal_univ, one_smul]
    linarith
  have hprod_lim : Tendsto (fun n => (μs n).prod (μs n)) atTop (𝓝 (μ₀.prod μ₀)) :=
    ProbabilityMeasure.continuous_prod.continuousAt.tendsto.comp (hlim.prodMk_nhds hlim)
  let dJ : J × J → ℝ := fun p => |p.1.1 - p.2.1|
  have hdJ_cont : Continuous dJ := by
    unfold dJ; exact ((continuous_subtype_val.comp continuous_fst).sub
      (continuous_subtype_val.comp continuous_snd)).abs
  have hclip_ge : ∀ N : ℕ, 0 ≤ ∫ p : J × J, CompactLog.clip dJ N p ∂((μ₀.prod μ₀ : ProbabilityMeasure (J × J)) : Measure (J × J)) := by
    intro N
    have hcontN : Continuous (CompactLog.clip dJ N) :=
      (continuous_const.max hdJ_cont).log fun p => (lt_max_of_lt_left (exp_pos _)).ne'
    have ht := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hprod_lim
      (BoundedContinuousFunction.mkOfCompact ⟨CompactLog.clip dJ N, hcontN⟩)
    refine ge_of_tendsto ht (Eventually.of_forall fun k => ?_)
    have hk := hK k
    have := hk.1.1
    have := hk.2.1
    have hfl_k := hk.2.2.1
    have hen_k := hk.2.2.2
    have hmap_prod : ((μs k : Measure J).map Subtype.val).prod ((μs k : Measure J).map Subtype.val) =
        ((μs k : Measure J).prod (μs k : Measure J)).map (Prod.map Subtype.val Subtype.val) :=
      Measure.map_prod_map _ _ continuous_subtype_val.measurable continuous_subtype_val.measurable
    have hg : Measurable (fun u : ℝ × ℝ => log |u.1 - u.2|) := by fun_prop
    have hint_k : Integrable (fun p : J × J => log (dJ p)) ((μs k : Measure J).prod (μs k : Measure J)) := by
      unfold TraceGood.finiteLog at hfl_k
      rw [hmap_prod, integrable_map_measure hg.aestronglyMeasurable
        (continuous_subtype_val.measurable.prodMap continuous_subtype_val.measurable).aemeasurable] at hfl_k
      exact hfl_k
    have hen_eq : (∫ p : J × J, log (dJ p) ∂(μs k : Measure J).prod (μs k : Measure J)) =
        TraceEmbedding.energy ((μs k : Measure J).map Subtype.val) := by
      unfold TraceEmbedding.energy
      rw [hmap_prod, integral_map
        (continuous_subtype_val.measurable.prodMap continuous_subtype_val.measurable).aemeasurable
        hg.aestronglyMeasurable]
      rfl
    have hdist_k : ∀ᵐ p : J × J ∂(μs k : Measure J).prod (μs k : Measure J), 0 < dJ p := by
      have h1 : ∀ᵐ p : ℝ × ℝ ∂(((μs k : Measure J).prod (μs k : Measure J)).map
          (Prod.map Subtype.val Subtype.val)), p ∈ ({q : ℝ × ℝ | q.1 = q.2}ᶜ : Set (ℝ × ℝ)) := by
        rw [← hmap_prod]
        exact TraceRepulsion.ae_distinct (μ := ((μs k : Measure J).map Subtype.val))
      have h2 := (ae_map_iff
        (continuous_subtype_val.measurable.prodMap continuous_subtype_val.measurable).aemeasurable
        (measurableSet_eq_fun measurable_fst measurable_snd).compl).mp h1
      exact h2.mono fun p hp => abs_pos.mpr (sub_ne_zero.mpr hp)
    have hint_clip : Integrable (CompactLog.clip dJ N) ((μs k : Measure J).prod (μs k : Measure J)) :=
      hcontN.integrable_of_hasCompactSupport (.of_compactSpace _)
    have hmono := integral_mono_ae hint_k hint_clip (hdist_k.mono fun p hp =>
      Real.log_le_log hp (le_max_right _ _))
    have hcoe : ((μs k).prod (μs k) : Measure (J × J)) =
        (μs k : Measure J).prod (μs k : Measure J) := rfl
    rw [hcoe]
    exact hen_k.trans (hen_eq ▸ hmono)
  obtain ⟨hpos_prod, hint_prod, hge_prod⟩ :=
    CompactLog.remove (μ := ((μ₀.prod μ₀ : ProbabilityMeasure (J × J)) : Measure (J × J)))
      hdJ_cont (fun p => abs_nonneg _) hclip_ge
  have hcoe0 : ((μ₀.prod μ₀ : ProbabilityMeasure (J × J)) : Measure (J × J)) =
      (μ₀ : Measure J).prod (μ₀ : Measure J) := rfl
  rw [hcoe0] at hpos_prod hint_prod hge_prod
  have hmap_prod0 : μ.prod μ =
      ((μ₀ : Measure J).prod (μ₀ : Measure J)).map (Prod.map Subtype.val Subtype.val) :=
    Measure.map_prod_map _ _ continuous_subtype_val.measurable continuous_subtype_val.measurable
  have hdiff : NullSingletonClass μ := by
    constructor
    intro x
    by_cases hx : x ∈ J
    · let y : J := ⟨x, hx⟩
      have hdiag : ((μ₀ : Measure J).prod (μ₀ : Measure J)) {(y, y)} = 0 := by
        refine measure_mono_null ?_ (ae_iff.mp hpos_prod)
        intro p hp
        obtain rfl := Set.mem_singleton_iff.mp hp
        simp [dJ]
      rw [← Set.singleton_prod_singleton, Measure.prod_prod] at hdiag
      have hy0 : (μ₀ : Measure J) {y} = 0 := (mul_eq_zero.mp hdiag).elim id id
      rw [show μ = (μ₀ : Measure J).map Subtype.val from rfl,
        Measure.map_apply continuous_subtype_val.measurable (measurableSet_singleton x)]
      have hpre : Subtype.val ⁻¹' ({x} : Set ℝ) = ({y} : Set J) := by
        ext z; simp [y, Subtype.ext_iff]
      rw [hpre, hy0]
    · rw [show μ = (μ₀ : Measure J).map Subtype.val from rfl,
        Measure.map_apply continuous_subtype_val.measurable (measurableSet_singleton x)]
      have hpre : Subtype.val ⁻¹' ({x} : Set ℝ) = (∅ : Set J) := by
        ext z; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false,
          iff_false]
        intro h; exact hx (h ▸ z.2)
      rw [hpre, measure_empty]
  have hg : Measurable (fun u : ℝ × ℝ => log |u.1 - u.2|) := by fun_prop
  have hfl : TraceGood.finiteLog μ := by
    unfold TraceGood.finiteLog
    rw [hmap_prod0, integrable_map_measure hg.aestronglyMeasurable
      (continuous_subtype_val.measurable.prodMap continuous_subtype_val.measurable).aemeasurable]
    exact hint_prod
  have hen : 0 ≤ TraceEmbedding.energy μ := by
    unfold TraceEmbedding.energy
    rw [hmap_prod0, integral_map
      (continuous_subtype_val.measurable.prodMap continuous_subtype_val.measurable).aemeasurable
      hg.aestronglyMeasurable]
    exact hge_prod
  exact ⟨hP, hdiff, hfl, hen⟩

/-- Attainment of the energy-constrained minimum `valK`. -/
theorem attains_K {a b : ℝ} (hab : 4 < b - a) (S : ι → Finset ℂ) (ell : ι → ℝ)
    (hell : ∀ i, 0 ≤ ell i) {F : ℝ → ℝ} (hF : ContinuousOn F (Set.Icc a b)) :
    ∃ μ, FeasibleK a b S ell μ ∧ (∫ x, F x ∂μ) = valK a b S ell F := by
  let J := Set.Icc a b
  have : Nonempty J := ⟨⟨a, le_rfl, by linarith⟩⟩
  have hne : ((fun μ => ∫ x, F x ∂μ) '' {μ | FeasibleK a b S ell μ}).Nonempty :=
    ⟨_, ⟨arcsine a b, arcsine_mem_K hab S ell hell, rfl⟩⟩
  have hseq : ∀ n : ℕ, ∃ μ, FeasibleK a b S ell μ ∧
      (∫ x, F x ∂μ) < valK a b S ell F + 1 / ((n : ℝ) + 1) := by
    intro n
    have hlt : valK a b S ell F < valK a b S ell F + 1 / ((n : ℝ) + 1) := by
      have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith
    obtain ⟨_, ⟨μ, hμ, rfl⟩, hlt'⟩ := (csInf_lt_iff (bddBelow_K hab S ell hF) hne).mp hlt
    exact ⟨μ, hμ, hlt'⟩
  choose μraw hKraw hvalraw using hseq
  have hp_pull : ∀ n : ℕ, IsProbabilityMeasure ((μraw n).comap (Subtype.val : J → ℝ)) := by
    intro n
    have := (hKraw n).1.1
    constructor
    rw [Measure.comap_apply Subtype.val Subtype.val_injective
      (fun s hs => (MeasurableEmbedding.subtype_coe measurableSet_Icc).measurableSet_image.mpr hs)
      _ MeasurableSet.univ, Set.image_univ, Subtype.range_coe]
    have hcompl : (μraw n) Jᶜ = 0 := ae_iff.mp (hKraw n).1.2.1
    have huniv := measure_add_measure_compl (μ := μraw n) (s := J) measurableSet_Icc
    rw [hcompl, add_zero, measure_univ] at huniv
    exact huniv
  let ν : ℕ → ProbabilityMeasure J :=
    fun n => ⟨(μraw n).comap (Subtype.val : J → ℝ), hp_pull n⟩
  have hpush : ∀ n : ℕ, ((ν n : Measure J).map Subtype.val) = μraw n := by
    intro n
    have := (hKraw n).1.1
    ext s hs
    rw [Measure.map_apply continuous_subtype_val.measurable hs]
    change (μraw n).comap Subtype.val (Subtype.val ⁻¹' s) = μraw n s
    rw [Measure.comap_apply Subtype.val Subtype.val_injective
      (fun t ht => (MeasurableEmbedding.subtype_coe measurableSet_Icc).measurableSet_image.mpr ht)
      _ (continuous_subtype_val.measurable hs)]
    have himg : (Subtype.val : J → ℝ) '' ((Subtype.val : J → ℝ) ⁻¹' s) = s ∩ J := by
      ext x; simp [and_comm]
    rw [himg]
    have hsub : (s ∩ J : Set ℝ) =ᵐ[μraw n] s := by
      filter_upwards [(hKraw n).1.2.1] with x hx
      exact propext ⟨fun h => h.1, fun h => ⟨h, hx⟩⟩
    exact measure_congr hsub
  obtain ⟨μ₀, φ, hφ, hlim⟩ := CompactSpace.tendsto_subseq ν
  have hKsub : ∀ n, FeasibleK a b S ell (((ν ∘ φ) n : Measure J).map Subtype.val) := by
    intro n
    simpa only [Function.comp_apply, hpush (φ n)] using hKraw (φ n)
  have hK0 := weak_limit_mem_K hab S ell hlim hKsub
  let μ : Measure ℝ := (μ₀ : Measure J).map Subtype.val
  have : IsProbabilityMeasure μ := hK0.1.1
  let Fcont : C(J, ℝ) := ⟨fun x => F x.1,
    hF.comp_continuous continuous_subtype_val fun x => x.2⟩
  have hFlim := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hlim
    (BoundedContinuousFunction.mkOfCompact Fcont)
  have hFeq : ∀ n, (∫ x : J, Fcont x ∂((ν (φ n) : Measure J))) = ∫ x, F x ∂μraw (φ n) := by
    intro n
    have : IsProbabilityMeasure ((ν (φ n) : Measure J).map Subtype.val) :=
      hpush (φ n) ▸ (hKraw (φ n)).1.1
    rw [← hpush (φ n)]
    exact (integral_map continuous_subtype_val.measurable.aemeasurable
      (integrable_of_continuousOn (hpush (φ n) ▸ (hKraw (φ n)).1.2.1) hF).aestronglyMeasurable).symm
  have hFeq0 : (∫ x : J, Fcont x ∂(μ₀ : Measure J)) = ∫ x, F x ∂μ :=
    (integral_map continuous_subtype_val.measurable.aemeasurable
      (integrable_of_continuousOn hK0.1.2.1 hF).aestronglyMeasurable).symm
  have hle : (∫ x, F x ∂μ) ≤ valK a b S ell F := by
    rw [← hFeq0]
    have hupper : Tendsto (fun n : ℕ => valK a b S ell F + 1 / ((φ n : ℝ) + 1)) atTop
        (𝓝 (valK a b S ell F)) := by
      have h0 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hφ.tendsto_atTop
      simpa using h0.const_add (valK a b S ell F)
    refine le_of_tendsto_of_tendsto hFlim hupper (Eventually.of_forall fun n => ?_)
    change (∫ x : J, Fcont x ∂((ν (φ n) : Measure J))) ≤ _
    rw [hFeq n]
    exact (hvalraw (φ n)).le
  exact ⟨μ, hK0, le_antisymm hle (csInf_le (bddBelow_K hab S ell hF) ⟨μ, hK0, rfl⟩)⟩

#print axioms dual_alternative
#print axioms strong_duality
#print axioms attains_P
#print axioms weak_limit_mem_K
#print axioms attains_K

end NeonInterval
end
