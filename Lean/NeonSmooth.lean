import NeonIntervalCore
import NeonMixture
import NeonDual
import IntervalRigidity
import TracePoissonUpper

/-!
Chart smoothing on a closed interval `[a, b]` of length `> 4`, regularized
dual minorant (5)/(7)/(C), linear energy rate when `valP < valK`, and
unconditional Theorem 2 (`AnalyticFaces.tex` §§2–3, `GeneralRigidity.md` §2).
-/

noncomputable section
open MeasureTheory Filter Finset Real Set TraceEmbedding TracePoisson TraceMajorant
open RootSplit.Circle LogKernel
open scoped Topology Classical ENNReal NNReal ComplexConjugate

namespace NeonSmooth

open NeonInterval

variable {ι : Type*}

/-! ### Interval chart and circle smoothing kernel -/

def chart (A B u : ℝ) : ℝ := (A + B * u ^ 2) / (1 + u ^ 2)

def endA (a b x : ℝ) : ℝ := if x ≤ (a + b) / 2 then a else b
def endB (a b x : ℝ) : ℝ := if x ≤ (a + b) / 2 then b else a

def paramS (a b x : ℝ) : ℝ :=
  if x ≤ (a + b) / 2 then Real.sqrt ((x - a) / (b - x))
  else Real.sqrt ((b - x) / (x - a))

lemma chart_mem_Icc_left {a b : ℝ} (hab : a ≤ b) (u : ℝ) :
    chart a b u ∈ Set.Icc a b := by
  have hd : 0 < 1 + u ^ 2 := by positivity
  unfold chart
  constructor
  · rw [le_div_iff₀ hd]; nlinarith [sq_nonneg u]
  · rw [div_le_iff₀ hd]; nlinarith [sq_nonneg u]

lemma chart_mem_Icc_right {a b : ℝ} (hab : a ≤ b) (u : ℝ) :
    chart b a u ∈ Set.Icc a b := by
  have hd : 0 < 1 + u ^ 2 := by positivity
  unfold chart
  constructor
  · rw [le_div_iff₀ hd]; nlinarith [sq_nonneg u]
  · rw [div_le_iff₀ hd]; nlinarith [sq_nonneg u]

lemma chart_end_mem_Icc {a b x : ℝ} (hab : a ≤ b) (u : ℝ) :
    chart (endA a b x) (endB a b x) u ∈ Set.Icc a b := by
  unfold endA endB
  split_ifs
  · exact chart_mem_Icc_left hab u
  · exact chart_mem_Icc_right hab u

lemma endB_mem_Icc {a b x : ℝ} (hab : a ≤ b) :
    endB a b x ∈ Set.Icc a b := by
  unfold endB
  split_ifs
  · exact ⟨hab, le_rfl⟩
  · exact ⟨le_rfl, hab⟩

lemma end_diff_abs {a b : ℝ} (hab : a ≤ b) (x : ℝ) :
    |endB a b x - endA a b x| = b - a := by
  unfold endA endB
  split_ifs
  · exact abs_of_nonneg (sub_nonneg.mpr hab)
  · rw [abs_sub_comm]; exact abs_of_nonneg (sub_nonneg.mpr hab)

lemma end_diff_norm {a b : ℝ} (hab : a ≤ b) (x : ℝ) :
    ‖(endB a b x : ℂ) - (endA a b x : ℂ)‖ = b - a := by
  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, end_diff_abs hab x]

lemma paramS_sq_le_one {a b x : ℝ} (hab : a < b) (hx : x ∈ Set.Icc a b) :
    (paramS a b x) ^ 2 ≤ 1 := by
  unfold paramS
  split_ifs with h
  · have hnum : 0 ≤ x - a := sub_nonneg.mpr hx.1
    have hden : 0 < b - x := by linarith
    rw [Real.sq_sqrt (div_nonneg hnum hden.le), div_le_one hden]
    linarith
  · have hnum : 0 ≤ b - x := sub_nonneg.mpr hx.2
    have hden : 0 < x - a := by linarith
    rw [Real.sq_sqrt (div_nonneg hnum hden.le), div_le_one hden]
    linarith

lemma chart_paramS {a b x : ℝ} (hab : a < b) (hx : x ∈ Set.Icc a b) :
    chart (endA a b x) (endB a b x) (paramS a b x) = x := by
  unfold chart endA endB paramS
  split_ifs with h
  · have hnum : 0 ≤ x - a := sub_nonneg.mpr hx.1
    have hden : 0 < b - x := by linarith
    rw [Real.sq_sqrt (div_nonneg hnum hden.le)]
    have hba : b - a ≠ 0 := by linarith
    field_simp [hden.ne', hba]
    ring
  · have hnum : 0 ≤ b - x := sub_nonneg.mpr hx.2
    have hden : 0 < x - a := by linarith
    rw [Real.sq_sqrt (div_nonneg hnum hden.le)]
    have hba : b - a ≠ 0 := by linarith
    field_simp [hden.ne', hba]
    ring

def shiftVal (y : ℝ) (u : ℂ) : ℝ :=
  (TraceMajorant.shift ((y : ℂ) * Complex.I) u).re

lemma shiftVal_ofReal {y : ℝ} {u : ℂ} (hu : ‖u‖ = 1) (hu' : u ≠ -1) :
    (shiftVal y u : ℂ) = TraceMajorant.shift ((y : ℂ) * Complex.I) u := by
  obtain ⟨t, ht⟩ := TraceMajorant.shift_real u y hu hu'
  rw [shiftVal, ht, Complex.ofReal_re]

lemma shiftVal_conj {y : ℝ} {u : ℂ} (hu : ‖u‖ = 1) (hu' : u ≠ -1) :
    shiftVal y (conj u) = -shiftVal y u := by
  have hc : u * conj u = 1 := by rw [Complex.mul_conj', hu]; simp
  have hu1 : u + 1 ≠ 0 := mt add_eq_zero_iff_eq_neg.mp hu'
  have hcu1 : conj u + 1 ≠ 0 := by
    intro h
    apply hu'
    have h' := congrArg (conj : ℂ → ℂ) h
    simp only [map_add, Complex.conj_conj, map_one, map_zero] at h'
    exact add_eq_zero_iff_eq_neg.mp h'
  have hsh : TraceMajorant.shift ((y : ℂ) * Complex.I) (conj u) =
      -TraceMajorant.shift ((y : ℂ) * Complex.I) u := by
    unfold TraceMajorant.shift
    rw [← neg_div, div_eq_div_iff hcu1 hu1]
    linear_combination -2 * (y : ℂ) * Complex.I * hc
  unfold shiftVal
  rw [hsh, Complex.neg_re]

def smoothMap (a b y x : ℝ) (u : ℂ) : ℝ :=
  if u = -1 then endB a b x
  else chart (endA a b x) (endB a b x) (paramS a b x + shiftVal y u)

lemma smoothMap_mem_Icc {a b y x : ℝ} (hab : a ≤ b) (u : ℂ) :
    smoothMap a b y x u ∈ Set.Icc a b := by
  unfold smoothMap
  split_ifs
  · exact endB_mem_Icc hab
  · exact chart_end_mem_Icc hab _

lemma measurable_endA (a b : ℝ) : Measurable (endA a b) := by
  unfold endA
  exact Measurable.ite measurableSet_Iic measurable_const measurable_const

lemma measurable_endB (a b : ℝ) : Measurable (endB a b) := by
  unfold endB
  exact Measurable.ite measurableSet_Iic measurable_const measurable_const

lemma measurable_paramS (a b : ℝ) : Measurable (paramS a b) := by
  unfold paramS
  refine Measurable.ite measurableSet_Iic ?_ ?_ <;> fun_prop

lemma measurable_shiftVal (y : ℝ) : Measurable (shiftVal y) := by
  unfold shiftVal TraceMajorant.shift
  fun_prop

lemma measurable_smoothMap_uncurry (a b y : ℝ) :
    Measurable (fun p : ℝ × ℂ => smoothMap a b y p.1 p.2) := by
  unfold smoothMap chart
  refine Measurable.ite ?_ ?_ ?_
  · exact (measurableSet_singleton (-1 : ℂ)).preimage measurable_snd
  · exact (measurable_endB a b).comp measurable_fst
  · have hA : Measurable (fun p : ℝ × ℂ => endA a b p.1) := (measurable_endA a b).comp measurable_fst
    have hB : Measurable (fun p : ℝ × ℂ => endB a b p.1) := (measurable_endB a b).comp measurable_fst
    have hS : Measurable (fun p : ℝ × ℂ => paramS a b p.1) := (measurable_paramS a b).comp measurable_fst
    have hV : Measurable (fun p : ℝ × ℂ => shiftVal y p.2) := (measurable_shiftVal y).comp measurable_snd
    fun_prop

lemma measurable_smoothMap (a b y x : ℝ) : Measurable (smoothMap a b y x) :=
  (measurable_smoothMap_uncurry a b y).comp (measurable_const.prodMk measurable_id)

def smoothLaw (a b y x : ℝ) : Measure ℝ :=
  (TraceCircleMeasure.ω 0 1).map (smoothMap a b y x)

instance smoothLaw_prob (a b y x : ℝ) : IsProbabilityMeasure (smoothLaw a b y x) :=
  Measure.isProbabilityMeasure_map (measurable_smoothMap a b y x).aemeasurable

lemma smoothLaw_support {a b y x : ℝ} (hab : a ≤ b) :
    ∀ᵐ w ∂smoothLaw a b y x, w ∈ Set.Icc a b :=
  (ae_map_iff (measurable_smoothMap a b y x).aemeasurable measurableSet_Icc).mpr
    (Eventually.of_forall fun u => smoothMap_mem_Icc hab u)

lemma shift_injOn {y : ℝ} (hy : 0 < y) :
    Set.InjOn (TraceMajorant.shift ((y : ℂ) * Complex.I)) {u : ℂ | u ≠ -1} := by
  intro u hu v hv heq
  have hu1 : u + 1 ≠ 0 := mt add_eq_zero_iff_eq_neg.mp hu
  have hv1 : v + 1 ≠ 0 := mt add_eq_zero_iff_eq_neg.mp hv
  have hyv : (y : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr hy.ne') Complex.I_ne_zero
  unfold TraceMajorant.shift at heq
  rw [div_eq_div_iff hu1 hv1] at heq
  have h2 : 2 * ((y : ℂ) * Complex.I) * (v - u) = 0 := by linear_combination heq
  have hvu : v - u = 0 :=
    (mul_eq_zero.mp h2).resolve_left (mul_ne_zero (by norm_num) hyv)
  exact (sub_eq_zero.mp hvu).symm

lemma smoothMap_preimage_finite {a b y x w : ℝ} (hab : a < b) (hy : 0 < y) :
    ({u : ℂ | ‖u‖ = 1 ∧ smoothMap a b y x u = w}).Finite := by
  have hAB : endA a b x ≠ endB a b x := by
    unfold endA endB; split_ifs <;> linarith
  let s := paramS a b x
  by_cases hw : w = endB a b x
  · refine (Set.finite_singleton (-1 : ℂ)).subset ?_
    intro u ⟨_, hwu⟩
    by_contra hu1
    simp only [Set.mem_singleton_iff] at hu1
    rw [smoothMap, if_neg hu1, chart, hw] at hwu
    have hd : 0 < 1 + (s + shiftVal y u) ^ 2 := by positivity
    rw [div_eq_iff hd.ne'] at hwu
    exact hAB (by linarith)
  · let r := Real.sqrt ((w - endA a b x) / (endB a b x - w))
    let f : ℂ → ℂ := TraceMajorant.shift ((y : ℂ) * Complex.I)
    let c1 : ℂ := ((r - s : ℝ) : ℂ)
    let c2 : ℂ := ((-r - s : ℝ) : ℂ)
    let u1 : ℂ := ((y : ℂ) * Complex.I - c1) / ((y : ℂ) * Complex.I + c1)
    let u2 : ℂ := ((y : ℂ) * Complex.I - c2) / ((y : ℂ) * Complex.I + c2)
    refine ((Set.finite_singleton u2).insert u1).subset ?_
    intro u ⟨hun, hwu⟩
    have hu1 : u ≠ -1 := by
      intro h; rw [smoothMap, if_pos h] at hwu; exact hw hwu.symm
    rw [smoothMap, if_neg hu1, chart] at hwu
    have hd : 0 < 1 + (s + shiftVal y u) ^ 2 := by positivity
    rw [div_eq_iff hd.ne'] at hwu
    have hbw : endB a b x - w ≠ 0 := sub_ne_zero.mpr (Ne.symm hw)
    have hsq : (s + shiftVal y u) ^ 2 = (w - endA a b x) / (endB a b x - w) := by
      rw [eq_div_iff hbw]; linarith
    have hr2 : r ^ 2 = (s + shiftVal y u) ^ 2 := by
      dsimp only [r]
      rw [← hsq, Real.sq_sqrt (sq_nonneg _)]
    have hcases : s + shiftVal y u = r ∨ s + shiftVal y u = -r := sq_eq_sq_iff_eq_or_eq_neg.mp hr2.symm
    have hsolve : ∀ c : ℝ, f u = (c : ℂ) → u = ((y : ℂ) * Complex.I - (c : ℂ)) / ((y : ℂ) * Complex.I + (c : ℂ)) := by
      intro c hc
      have hden : (y : ℂ) * Complex.I + (c : ℂ) ≠ 0 := by
        intro h0
        have him := congrArg Complex.im h0
        simp at him
        linarith
      have hu1' : u + 1 ≠ 0 := mt add_eq_zero_iff_eq_neg.mp hu1
      unfold f TraceMajorant.shift at hc
      rw [div_eq_iff hu1'] at hc
      rw [eq_div_iff hden]
      linear_combination -hc
    have hfu : f u = (shiftVal y u : ℂ) := (shiftVal_ofReal hun hu1).symm
    rcases hcases with h1 | h2
    · left
      exact hsolve (r - s) (by rw [hfu]; exact congrArg Complex.ofReal (by linarith))
    · right
      exact hsolve (-r - s) (by rw [hfu]; exact congrArg Complex.ofReal (by linarith))

lemma omega_ae_sphere : ∀ᵐ u : ℂ ∂TraceCircleMeasure.ω 0 1, ‖u‖ = 1 := by
  rw [TraceCircleMeasure.ω, ae_iff]
  have hset : {a : ℂ | ¬ ‖a‖ = 1} = {a : ℂ | ‖a‖ = 1}ᶜ := rfl
  rw [hset, Measure.smul_apply, Measure.map_apply (continuous_circleMap 0 1).measurable
    (measurableSet_eq_fun continuous_norm.measurable measurable_const).compl]
  have hempty : circleMap 0 1 ⁻¹' {u : ℂ | ‖u‖ = 1}ᶜ = ∅ := by
    ext θ; simp [norm_circleMap_zero]
  rw [hempty, measure_empty, smul_zero]

lemma smoothLaw_diffuse {a b y x : ℝ} (hab : a < b) (hy : 0 < y) :
    NullSingletonClass (smoothLaw a b y x) := by
  constructor
  intro w
  rw [smoothLaw, Measure.map_apply (measurable_smoothMap a b y x)
    (measurableSet_singleton w)]
  have h1 : (TraceCircleMeasure.ω 0 1) (smoothMap a b y x ⁻¹' {w}) ≤
      (TraceCircleMeasure.ω 0 1) {u : ℂ | ‖u‖ = 1 ∧ smoothMap a b y x u = w} +
      (TraceCircleMeasure.ω 0 1) {u : ℂ | ¬ ‖u‖ = 1} := by
    calc (TraceCircleMeasure.ω 0 1) (smoothMap a b y x ⁻¹' {w})
        ≤ (TraceCircleMeasure.ω 0 1) ({u : ℂ | ‖u‖ = 1 ∧ smoothMap a b y x u = w} ∪
            {u : ℂ | ¬ ‖u‖ = 1}) := measure_mono fun u hu => by
              by_cases hn : ‖u‖ = 1
              · exact Or.inl ⟨hn, hu⟩
              · exact Or.inr hn
      _ ≤ _ := measure_union_le _ _
  have h2 : (TraceCircleMeasure.ω 0 1) {u : ℂ | ‖u‖ = 1 ∧ smoothMap a b y x u = w} = 0 := by
    have := TraceCircleMeasure.no_atom 0 zero_lt_one
    exact (smoothMap_preimage_finite hab hy).measure_zero _
  have h3 : (TraceCircleMeasure.ω 0 1) {u : ℂ | ¬ ‖u‖ = 1} = 0 := ae_iff.mp omega_ae_sphere
  rw [h2, h3, add_zero] at h1
  exact nonpos_iff_eq_zero.mp h1

/-! ### Potential lower bound (5a) -/

private lemma denom_cayley_mean (s y : ℝ) (hy : 0 < y) :
    circleAverage (cayleyLog ((s : ℂ) - Complex.I) ((y : ℂ) * Complex.I)) 0 1 +
    circleAverage (cayleyLog ((s : ℂ) + Complex.I) ((y : ℂ) * Complex.I)) 0 1 =
      log (s ^ 2 + (1 + y) ^ 2) := by
  rw [cayley_mean, cayley_mean]
  have h1 : ‖(s : ℂ) - Complex.I - (y : ℂ) * Complex.I‖ = Real.sqrt (s ^ 2 + (1 + y) ^ 2) := by
    rw [show (s : ℂ) - Complex.I - (y : ℂ) * Complex.I = (s : ℂ) + (-(1 + y) : ℝ) * Complex.I by
      push_cast; ring, Complex.norm_def, Complex.normSq_apply]
    simp; ring_nf
  have h2 : ‖(s : ℂ) - Complex.I + (y : ℂ) * Complex.I‖ ≤ Real.sqrt (s ^ 2 + (1 + y) ^ 2) := by
    rw [show (s : ℂ) - Complex.I + (y : ℂ) * Complex.I = (s : ℂ) + ((y - 1 : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.norm_def, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.add_im,
      Complex.mul_im, zero_add]
    exact Real.sqrt_le_sqrt (by nlinarith)
  have h3 : ‖(s : ℂ) + Complex.I + (y : ℂ) * Complex.I‖ = Real.sqrt (s ^ 2 + (1 + y) ^ 2) := by
    rw [show (s : ℂ) + Complex.I + (y : ℂ) * Complex.I = (s : ℂ) + ((1 + y : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.norm_def, Complex.normSq_apply]
    simp; ring_nf
  have h4 : ‖(s : ℂ) + Complex.I - (y : ℂ) * Complex.I‖ ≤ Real.sqrt (s ^ 2 + (1 + y) ^ 2) := by
    rw [show (s : ℂ) + Complex.I - (y : ℂ) * Complex.I = (s : ℂ) + ((1 - y : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.norm_def, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.add_im,
      Complex.mul_im, zero_add]
    exact Real.sqrt_le_sqrt (by nlinarith)
  rw [h1, max_eq_left h2, h3, max_eq_right h4, Real.log_sqrt (by positivity)]
  ring

private lemma omega_of_codiscrete {P : ℂ → Prop}
    (h : ∀ᶠ u in TraceMajorant.Avg.onCircle, P u) :
    ∀ᵐ u : ℂ ∂TraceCircleMeasure.ω 0 1, P u := by
  rw [TraceMajorant.Avg.onCircle, Filter.Eventually, mem_codiscreteWithin] at h
  let S := Metric.sphere (0 : ℂ) |(1 : ℝ)|
  have hcov : ∀ z ∈ S, ∃ U : Set ℂ, IsOpen U ∧ z ∈ U ∧ U ∩ (S \ {x | P x}) ⊆ {z} := by
    intro z hz
    have hdisj : Disjoint (𝓝[≠] z) (𝓟 (S \ {x | P x})) := h z hz
    rw [Filter.disjoint_iff] at hdisj
    obtain ⟨V, hV, W, hW, hVW⟩ := hdisj
    rw [mem_nhdsWithin] at hV
    obtain ⟨U, hUo, hzU, hUV⟩ := hV
    refine ⟨U, hUo, hzU, ?_⟩
    intro w ⟨hwU, hwBad⟩
    by_contra hne
    have hwV : w ∈ V := hUV ⟨hwU, hne⟩
    have hwW : w ∈ W := (Filter.mem_principal.mp hW) hwBad
    exact Set.disjoint_left.mp hVW hwV hwW
  choose U hUo hzU hUsub using hcov
  have hcomp : IsCompact S := isCompact_sphere (0 : ℂ) |(1 : ℝ)|
  obtain ⟨F, hFsub⟩ := isCompact_iff_finite_subcover.mp hcomp
    (fun z : S => U z.1 z.2) (fun z => hUo z.1 z.2)
    (fun z hz => Set.mem_iUnion.mpr ⟨⟨z, hz⟩, hzU z hz⟩)
  have hfin : (S \ {x | P x}).Finite := by
    refine (F.image Subtype.val).finite_toSet.subset ?_
    intro w ⟨hwS, hwnP⟩
    have hwU := hFsub hwS
    simp only [Set.mem_iUnion] at hwU
    obtain ⟨z, hzF, hwUz⟩ := hwU
    have hwz : w = z.1 := Set.mem_singleton_iff.mp (hUsub z.1 z.2 ⟨hwUz, hwS, hwnP⟩)
    exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨z, hzF, hwz.symm⟩)
  have hno := TraceCircleMeasure.no_atom 0 zero_lt_one
  have hzero : (TraceCircleMeasure.ω 0 1) (S \ {x | P x}) = 0 := hfin.measure_zero _
  have hae1 : ∀ᵐ u : ℂ ∂TraceCircleMeasure.ω 0 1, u ∉ (S \ {x | P x}) := by
    have hset : {a : ℂ | ¬ a ∉ S \ {x | P x}} = S \ {x | P x} := by ext a; simp
    rw [ae_iff, hset]; exact hzero
  filter_upwards [omega_ae_sphere, hae1] with u hu hnot
  by_contra hnP
  exact hnot ⟨by simpa [S, mem_sphere_zero_iff_norm] using hu, hnP⟩

theorem smooth_potential_lower {a b y x : ℝ} (hab : 4 < b - a) (hx : x ∈ Set.Icc a b)
    (hy0 : 0 < y) (hy1 : y ≤ 1) (z : ℂ) :
    Integrable (fun w : ℝ => log ‖(w : ℂ) - z‖) (smoothLaw a b y x) ∧
    log (max (y ^ 2 / 2) ‖(x : ℂ) - z‖) - 2 * y ≤
      ∫ w : ℝ, log ‖(w : ℂ) - z‖ ∂smoothLaw a b y x := by
  let A0 := endA a b x
  let B0 := endB a b x
  let s := paramS a b x
  let A : ℂ := (A0 : ℂ) - z
  let B : ℂ := (B0 : ℂ) - z
  let v : ℂ := (y : ℂ) * Complex.I
  have hv : v ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hy0.ne') Complex.I_ne_zero
  obtain ⟨r, hr0⟩ := IsAlgClosed.exists_pow_nat_eq (-A / B) (show 0 < 2 by decide)
  have hr : B ≠ 0 → r ^ 2 = -A / B := fun _ => hr0
  let denomFn : ℂ → ℝ := fun u => cayleyLog ((s : ℂ) - Complex.I) v u + cayleyLog ((s : ℂ) + Complex.I) v u
  let numFn : ℂ → ℝ :=
    if B = 0 then fun _ => log ‖A‖
    else fun u => log ‖B‖ + (cayleyLog ((s : ℂ) - r) v u + cayleyLog ((s : ℂ) + r) v u)
  let modelFn : ℂ → ℝ := fun u => numFn u - denomFn u
  have hden_avg : TraceMajorant.Avg denomFn (log (s ^ 2 + (1 + y) ^ 2)) := by
    refine ⟨((TraceMajorant.mean_cayley _ _).add (TraceMajorant.mean_cayley _ _)).1, ?_⟩
    rw [((TraceMajorant.mean_cayley _ _).add (TraceMajorant.mean_cayley _ _)).2]
    exact denom_cayley_mean s y hy0
  have hnum_avg : TraceMajorant.Avg numFn (IntervalRigidity.numMean A B r s y) := by
    unfold numFn IntervalRigidity.numMean
    split_ifs
    · exact TraceMajorant.Avg.const _
    · exact (TraceMajorant.Avg.const _).add
        ((TraceMajorant.mean_cayley _ _).add (TraceMajorant.mean_cayley _ _))
  have hmod_ci : CircleIntegrable modelFn 0 1 := hnum_avg.1.sub hden_avg.1
  have hmod_avg : circleAverage modelFn 0 1 = IntervalRigidity.chartMean A B r s y := by
    unfold modelFn IntervalRigidity.chartMean
    rw [circleAverage_fun_sub hnum_avg.1 hden_avg.1, hnum_avg.2, hden_avg.2]
  have hmod_meas : Measurable modelFn := by
    unfold modelFn numFn denomFn cayleyLog
    split_ifs <;> fun_prop
  have hmod_int : Integrable modelFn (TraceCircleMeasure.ω 0 1) :=
    TraceCircleMeasure.int_circle hmod_meas hmod_ci
  have hcod : ∀ᶠ u in TraceMajorant.Avg.onCircle,
      log ‖((smoothMap a b y x u : ℝ) : ℂ) - z‖ = modelFn u := by
    filter_upwards [TraceMajorant.ae_paired (s : ℂ) v Complex.I hv,
      TraceMajorant.ae_paired (s : ℂ) v r hv,
      self_mem_codiscreteWithin (Metric.sphere (0 : ℂ) |(1 : ℝ)|),
      compl_singleton_mem_codiscreteWithin (-1 : ℂ)] with u hden hnum hsph hu1
    have hun : ‖u‖ = 1 := by simpa [mem_sphere_zero_iff_norm] using hsph
    have hu1' : u ≠ -1 := hu1
    have hsh : (shiftVal y u : ℂ) = TraceMajorant.shift v u := shiftVal_ofReal hun hu1'
    have hreal_d : ((1 + (s + shiftVal y u) ^ 2 : ℝ) : ℂ) = ((s : ℂ) + TraceMajorant.shift v u) ^ 2 - Complex.I ^ 2 := by
      rw [Complex.I_sq, sub_neg_eq_add, ← hsh]; push_cast; ring
    have hsm : ((smoothMap a b y x u : ℝ) : ℂ) - z =
        (A + B * ((s : ℂ) + TraceMajorant.shift v u) ^ 2) /
          (((s : ℂ) + TraceMajorant.shift v u) ^ 2 - Complex.I ^ 2) := by
      rw [smoothMap, if_neg hu1', chart, ← hreal_d, ← hsh]
      have hd0 : (1 + ((s : ℂ) + (shiftVal y u : ℂ)) ^ 2) ≠ 0 := by
        have : ((1 + (s + shiftVal y u) ^ 2 : ℝ) : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (by positivity)
        simpa using this
      dsimp only [A, B, A0, B0, s] at hd0 ⊢
      push_cast
      field_simp [hd0]
      ring
    rw [hsm]
    by_cases hB : B = 0
    · have hA0 : A ≠ 0 := by
        intro hA
        have hBA : B - A = 0 := by rw [hB, hA, sub_self]
        have hBA' : ‖B - A‖ = b - a := by
          have : B - A = (B0 : ℂ) - (A0 : ℂ) := by unfold A B; ring
          rw [this]; exact end_diff_norm (by linarith) x
        rw [hBA, norm_zero] at hBA'
        linarith
      rw [hB, zero_mul, add_zero, norm_div,
        log_div (norm_ne_zero_iff.mpr hA0) (norm_ne_zero_iff.mpr hden.1)]
      simp only [modelFn, numFn, denomFn, if_pos hB, hden.2]
    · have hfac : A + B * ((s : ℂ) + TraceMajorant.shift v u) ^ 2 =
          B * (((s : ℂ) + TraceMajorant.shift v u) ^ 2 - r ^ 2) := by
        rw [hr hB]; field_simp [hB]; ring
      rw [hfac, norm_div, norm_mul,
        log_div (mul_ne_zero (norm_ne_zero_iff.mpr hB) (norm_ne_zero_iff.mpr hnum.1))
          (norm_ne_zero_iff.mpr hden.1),
        log_mul (norm_ne_zero_iff.mpr hB) (norm_ne_zero_iff.mpr hnum.1)]
      simp only [modelFn, numFn, denomFn, if_neg hB, hnum.2, hden.2]
  have hae : (fun u => log ‖((smoothMap a b y x u : ℝ) : ℂ) - z‖) =ᵐ[TraceCircleMeasure.ω 0 1] modelFn :=
    omega_of_codiscrete hcod
  have hlog_meas : Measurable (fun w : ℝ => log ‖(w : ℂ) - z‖) := by fun_prop
  rw [smoothLaw, integrable_map_measure hlog_meas.aestronglyMeasurable
      (measurable_smoothMap a b y x).aemeasurable,
    integral_map (measurable_smoothMap a b y x).aemeasurable hlog_meas.aestronglyMeasurable]
  refine ⟨hmod_int.congr hae.symm, ?_⟩
  change _ ≤ ∫ u, log ‖((smoothMap a b y x u : ℝ) : ℂ) - z‖ ∂TraceCircleMeasure.ω 0 1
  rw [integral_congr_ae hae, TraceCircleMeasure.avg_circle 0 1 hmod_meas, hmod_avg]
  have hnum_eq : IntervalRigidity.num A B s = ((1 + s ^ 2 : ℝ) : ℂ) * ((x : ℂ) - z) := by
    have hch := chart_paramS (by linarith : a < b) hx
    have hchC : ((chart A0 B0 s : ℝ) : ℂ) = (x : ℂ) := congrArg Complex.ofReal hch
    unfold chart at hchC
    have hd0 : (1 + (s : ℂ) ^ 2) ≠ 0 := by
      have : ((1 + s ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
      simpa using this
    unfold IntervalRigidity.num A B
    push_cast at hchC ⊢
    rw [div_eq_iff hd0] at hchC
    linear_combination hchC
  have hnorm_eq : ‖IntervalRigidity.num A B s‖ / (1 + s ^ 2) = ‖(x : ℂ) - z‖ := by
    rw [hnum_eq, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < 1 + s ^ 2),
      mul_div_cancel_left₀ _ (by positivity : (1 + s ^ 2 : ℝ) ≠ 0)]
  have hBA : 4 ≤ ‖B - A‖ := by
    have : B - A = (B0 : ℂ) - (A0 : ℂ) := by unfold A B; ring
    rw [this, end_diff_norm (by linarith) x]; linarith
  have hlow := IntervalRigidity.chart_lower A B r s y
    (paramS_sq_le_one (by linarith) hx) hy0 hy1 hBA hr
  rwa [hnorm_eq] at hlow

/-! ### C² field average (5b) -/

structure C2Bound (a b : ℝ) (F : ℝ → ℝ) (M0 M1 M2 : ℝ) : Prop where
  hM0_nn : 0 ≤ M0
  hM1_nn : 0 ≤ M1
  hM2_nn : 0 ≤ M2
  diff1 : ∀ x ∈ Set.Icc a b, DifferentiableAt ℝ F x
  diff2 : ∀ x ∈ Set.Icc a b, DifferentiableAt ℝ (deriv F) x
  bound0 : ∀ x ∈ Set.Icc a b, |F x| ≤ M0
  bound1 : ∀ x ∈ Set.Icc a b, |deriv F x| ≤ M1
  bound2 : ∀ x ∈ Set.Icc a b, |deriv (deriv F) x| ≤ M2

lemma C2Bound.continuousOn {a b M0 M1 M2 : ℝ} {F : ℝ → ℝ} (hF : C2Bound a b F M0 M1 M2) :
    ContinuousOn F (Set.Icc a b) :=
  fun x hx => (hF.diff1 x hx).continuousAt.continuousWithinAt

def clamp (a b x : ℝ) : ℝ := max a (min b x)

lemma clamp_mem_Icc {a b : ℝ} (hab : a ≤ b) (x : ℝ) : clamp a b x ∈ Set.Icc a b :=
  ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩

lemma clamp_eq_self {a b x : ℝ} (hx : x ∈ Set.Icc a b) : clamp a b x = x := by
  unfold clamp
  rw [min_eq_right hx.2, max_eq_right hx.1]

lemma continuous_comp_clamp {a b : ℝ} (hab : a ≤ b) {F : ℝ → ℝ}
    (hF : ContinuousOn F (Set.Icc a b)) : Continuous (fun x => F (clamp a b x)) :=
  hF.comp_continuous (continuous_const.max (continuous_const.min continuous_id))
    (clamp_mem_Icc hab)

def fieldConst (a b M0 M1 M2 : ℝ) : ℝ :=
  M2 * (b - a) ^ 2 + 6 * M1 * (b - a) + 2 * M0 / log 2

lemma fieldConst_nonneg {a b M0 M1 M2 : ℝ} (hab : a ≤ b)
    (h0 : 0 ≤ M0) (h1 : 0 ≤ M1) (h2 : 0 ≤ M2) : 0 ≤ fieldConst a b M0 M1 M2 := by
  have hba : 0 ≤ b - a := sub_nonneg.mpr hab
  have hl2 : 0 < log 2 := log_pos (by norm_num)
  unfold fieldConst
  positivity

private lemma chart_hasDerivAt (A B u : ℝ) :
    HasDerivAt (chart A B) (2 * (B - A) * u / (1 + u ^ 2) ^ 2) u := by
  unfold chart
  have hden : 1 + u ^ 2 ≠ 0 := by positivity
  have hp2 : HasDerivAt (fun t : ℝ => t ^ 2) (2 * u) u := by
    have := hasDerivAt_pow 2 u
    rwa [show ((2 : ℕ) : ℝ) * u ^ (2 - 1) = 2 * u by norm_num] at this
  have h1 : HasDerivAt (fun t : ℝ => A + B * t ^ 2) (2 * B * u) u := by
    have := (hp2.const_mul B).const_add A
    rwa [show B * (2 * u) = 2 * B * u by ring] at this
  have h2 : HasDerivAt (fun t : ℝ => 1 + t ^ 2) (2 * u) u := hp2.const_add 1
  have hq := h1.div h2 hden
  rwa [show (2 * B * u * (1 + u ^ 2) - (A + B * u ^ 2) * (2 * u)) / (1 + u ^ 2) ^ 2 =
      2 * (B - A) * u / (1 + u ^ 2) ^ 2 by ring] at hq

private lemma chart_deriv_hasDerivAt (A B u : ℝ) :
    HasDerivAt (fun t : ℝ => 2 * (B - A) * t / (1 + t ^ 2) ^ 2)
      (2 * (B - A) * (1 - 3 * u ^ 2) / (1 + u ^ 2) ^ 3) u := by
  have hd0 : 1 + u ^ 2 ≠ 0 := by positivity
  have hden : (1 + u ^ 2) ^ 2 ≠ 0 := by positivity
  have h1 : HasDerivAt (fun t : ℝ => 2 * (B - A) * t) (2 * (B - A)) u := by
    simpa using (hasDerivAt_id u).const_mul (2 * (B - A))
  have hp2 : HasDerivAt (fun t : ℝ => t ^ 2) (2 * u) u := by
    have := hasDerivAt_pow 2 u
    rwa [show ((2 : ℕ) : ℝ) * u ^ (2 - 1) = 2 * u by norm_num] at this
  have h2 : HasDerivAt (fun t : ℝ => (1 + t ^ 2) ^ 2) (4 * u * (1 + u ^ 2)) u := by
    have hinner : HasDerivAt (fun t : ℝ => 1 + t ^ 2) (2 * u) u := hp2.const_add 1
    have hpow := hinner.pow 2
    rwa [show ((2 : ℕ) : ℝ) * (1 + u ^ 2) ^ (2 - 1) * (2 * u) = 4 * u * (1 + u ^ 2) by
      norm_num; ring] at hpow
  have hq := h1.div h2 hden
  rwa [show (2 * (B - A) * (1 + u ^ 2) ^ 2 - 2 * (B - A) * u * (4 * u * (1 + u ^ 2))) /
      ((1 + u ^ 2) ^ 2) ^ 2 = 2 * (B - A) * (1 - 3 * u ^ 2) / (1 + u ^ 2) ^ 3 by
        field_simp [hd0]; ring] at hq

private lemma chart_deriv_abs_le (A B u : ℝ) :
    |2 * (B - A) * u / (1 + u ^ 2) ^ 2| ≤ |B - A| := by
  have hd : 0 < (1 + u ^ 2) ^ 2 := by positivity
  rw [abs_div, abs_of_pos hd, div_le_iff₀ hd, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  have h2u : 2 * |u| ≤ 1 + u ^ 2 := by nlinarith [sq_nonneg (|u| - 1), sq_abs u]
  have h1 : 1 + u ^ 2 ≤ (1 + u ^ 2) ^ 2 := by nlinarith [sq_nonneg u]
  nlinarith [abs_nonneg (B - A)]

private lemma chart_deriv2_abs_le (A B u : ℝ) :
    |2 * (B - A) * (1 - 3 * u ^ 2) / (1 + u ^ 2) ^ 3| ≤ 6 * |B - A| := by
  have hd : 0 < (1 + u ^ 2) ^ 3 := by positivity
  rw [abs_div, abs_of_pos hd, div_le_iff₀ hd, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  have hnum : |1 - 3 * u ^ 2| ≤ 3 * (1 + u ^ 2) ^ 3 := by
    rw [abs_le]
    have h1 : 1 ≤ (1 + u ^ 2) ^ 2 := by nlinarith [sq_nonneg u]
    constructor <;> nlinarith [sq_nonneg u]
  nlinarith [abs_nonneg (B - A)]

private lemma sym_diff_bound {g g' g'' : ℝ → ℝ} {K2 : ℝ} (_hK2 : 0 ≤ K2)
    (h1 : ∀ u, HasDerivAt g (g' u) u) (h2 : ∀ u, HasDerivAt g' (g'' u) u)
    (hb : ∀ u, |g'' u| ≤ K2) (s t : ℝ) :
    |g (s + t) + g (s - t) - 2 * g s| ≤ K2 * t ^ 2 := by
  have hnonneg : ∀ r : ℝ, 0 ≤ r → |g (s + r) + g (s - r) - 2 * g s| ≤ K2 * r ^ 2 := by
    intro r hr
    have hgp : ∀ u : ℝ, 0 ≤ u → |g' (s + u) - g' (s - u)| ≤ 2 * K2 * u := by
      intro u hu
      have hdiff : ∀ x ∈ Set.Icc (s - u) (s + u), HasDerivAt g' (g'' x) x := fun x _ => h2 x
      have hlip : ‖g' (s + u) - g' (s - u)‖ ≤ K2 * ‖(s + u) - (s - u)‖ :=
        Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
          (fun x hx => (hdiff x hx).hasDerivWithinAt)
          (fun x _ => by simpa [Real.norm_eq_abs] using hb x)
          (convex_Icc _ _) (Set.left_mem_Icc.mpr (by linarith)) (Set.right_mem_Icc.mpr (by linarith))
      rw [Real.norm_eq_abs, Real.norm_eq_abs, show s + u - (s - u) = 2 * u by ring] at hlip
      rw [abs_of_nonneg (show 0 ≤ 2 * u by linarith)] at hlip
      linarith
    let h : ℝ → ℝ := fun u => g (s + u) + g (s - u) - 2 * g s
    have hh_deriv : ∀ u, HasDerivAt h (g' (s + u) - g' (s - u)) u := by
      intro u
      have ha : HasDerivAt (fun v : ℝ => g (s + v)) (g' (s + u)) u := by
        have := HasDerivAt.comp u (h1 (s + u)) ((hasDerivAt_id u).const_add s)
        simpa [Function.comp_def] using this
      have hb' : HasDerivAt (fun v : ℝ => g (s - v)) (-g' (s - u)) u := by
        have := HasDerivAt.comp u (h1 (s - u)) ((hasDerivAt_id u).const_sub s)
        simpa [Function.comp_def] using this
      have hadd := (ha.add hb').sub_const (2 * g s)
      simpa [h, sub_eq_add_neg] using hadd
    have h0 : h 0 = 0 := by unfold h; ring
    have hupper : h r ≤ K2 * r ^ 2 := by
      let f : ℝ → ℝ := fun u => K2 * u ^ 2 - h u
      have hf0 : f 0 = 0 := by unfold f; rw [h0]; ring
      have hf_deriv : ∀ u ∈ Set.Icc (0 : ℝ) r,
          HasDerivAt f (2 * K2 * u - (g' (s + u) - g' (s - u))) u := by
        intro u _
        have hq : HasDerivAt (fun v : ℝ => K2 * v ^ 2) (2 * K2 * u) u := by
          have hp2 := (hasDerivAt_pow 2 u).const_mul K2
          rwa [show K2 * (((2 : ℕ) : ℝ) * u ^ (2 - 1)) = 2 * K2 * u by norm_num; ring] at hp2
        exact hq.sub (hh_deriv u)
      have hmono : MonotoneOn f (Set.Icc 0 r) := by
        apply monotoneOn_of_deriv_nonneg (convex_Icc 0 r)
        · exact fun u hu => (hf_deriv u hu).continuousAt.continuousWithinAt
        · exact fun u hu => (hf_deriv u (interior_subset hu)).differentiableAt.differentiableWithinAt
        · intro u hu
          have hu' := interior_subset hu
          rw [(hf_deriv u hu').deriv]
          have := (abs_le.mp (hgp u hu'.1)).2
          linarith
      have := hmono (Set.left_mem_Icc.mpr hr) (Set.right_mem_Icc.mpr hr) hr
      unfold f at this
      linarith [hf0]
    have hlower : -K2 * r ^ 2 ≤ h r := by
      let f : ℝ → ℝ := fun u => K2 * u ^ 2 + h u
      have hf0 : f 0 = 0 := by unfold f; rw [h0]; ring
      have hf_deriv : ∀ u ∈ Set.Icc (0 : ℝ) r,
          HasDerivAt f (2 * K2 * u + (g' (s + u) - g' (s - u))) u := by
        intro u _
        have hq : HasDerivAt (fun v : ℝ => K2 * v ^ 2) (2 * K2 * u) u := by
          have hp2 := (hasDerivAt_pow 2 u).const_mul K2
          rwa [show K2 * (((2 : ℕ) : ℝ) * u ^ (2 - 1)) = 2 * K2 * u by norm_num; ring] at hp2
        exact hq.add (hh_deriv u)
      have hmono : MonotoneOn f (Set.Icc 0 r) := by
        apply monotoneOn_of_deriv_nonneg (convex_Icc 0 r)
        · exact fun u hu => (hf_deriv u hu).continuousAt.continuousWithinAt
        · exact fun u hu => (hf_deriv u (interior_subset hu)).differentiableAt.differentiableWithinAt
        · intro u hu
          have hu' := interior_subset hu
          rw [(hf_deriv u hu').deriv]
          have := (abs_le.mp (hgp u hu'.1)).1
          linarith
      have := hmono (Set.left_mem_Icc.mpr hr) (Set.right_mem_Icc.mpr hr) hr
      unfold f at this
      linarith [hf0]
    exact abs_le.mpr ⟨by linarith, hupper⟩
  rcases le_total 0 t with ht | ht
  · exact hnonneg t ht
  · have := hnonneg (-t) (neg_nonneg.mpr ht)
    rw [neg_sq, sub_neg_eq_add, add_comm (g (s + -t)), ← sub_eq_add_neg] at this
    exact this

private lemma circleAverage_conj (f : ℂ → ℝ) :
    circleAverage (fun u => f (conj u)) 0 1 = circleAverage f 0 1 := by
  unfold Real.circleAverage
  congr 1
  have hconj : ∀ θ : ℝ, conj (circleMap 0 1 θ) = circleMap 0 1 (2 * π - θ) := by
    intro θ
    simp only [circleMap, zero_add, Complex.ofReal_one, one_mul, ← Complex.exp_conj,
      map_mul, Complex.conj_ofReal, Complex.conj_I]
    rw [show ((2 * π - θ : ℝ) : ℂ) * Complex.I = (2 * π * Complex.I) + ((θ : ℂ) * -Complex.I) by
      push_cast; ring, Complex.exp_add, Complex.exp_two_pi_mul_I, one_mul]
  simp_rw [hconj]
  simpa using intervalIntegral.integral_comp_sub_left (fun θ => f (circleMap 0 1 θ)) (2 * π) (a := 0) (b := 2 * π)

private lemma circleIntegrable_of_bounded {f : ℂ → ℝ} (hm : Measurable f) {M : ℝ}
    (hb : ∀ u : ℂ, |f u| ≤ M) : CircleIntegrable f 0 1 := by
  unfold CircleIntegrable
  have hcomp : Measurable (fun θ : ℝ => f (circleMap 0 1 θ)) :=
    hm.comp (continuous_circleMap 0 1).measurable
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by positivity : (0 : ℝ) ≤ 2 * π)]
  refine (integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := M)).mono'
    hcomp.aestronglyMeasurable (Eventually.of_forall fun θ => ?_)
  simpa [Real.norm_eq_abs] using hb (circleMap 0 1 θ)

theorem smooth_field_bound {a b y x M0 M1 M2 : ℝ} (hab : a < b) (hx : x ∈ Set.Icc a b)
    (hy0 : 0 < y) {F : ℝ → ℝ} (hF : C2Bound a b F M0 M1 M2) :
    Integrable F (smoothLaw a b y x) ∧
    |(∫ w, F w ∂smoothLaw a b y x) - F x| ≤ 2 * fieldConst a b M0 M1 M2 * y := by
  have hab' : a ≤ b := hab.le
  let A0 := endA a b x
  let B0 := endB a b x
  let s := paramS a b x
  let g : ℝ → ℝ := fun u => F (chart A0 B0 u)
  let g' : ℝ → ℝ := fun u => deriv F (chart A0 B0 u) * (2 * (B0 - A0) * u / (1 + u ^ 2) ^ 2)
  let g'' : ℝ → ℝ := fun u =>
    deriv (deriv F) (chart A0 B0 u) * (2 * (B0 - A0) * u / (1 + u ^ 2) ^ 2) ^ 2 +
    deriv F (chart A0 B0 u) * (2 * (B0 - A0) * (1 - 3 * u ^ 2) / (1 + u ^ 2) ^ 3)
  have hch_mem : ∀ u, chart A0 B0 u ∈ Set.Icc a b := fun u => chart_end_mem_Icc hab' u
  have hg1 : ∀ u, HasDerivAt g (g' u) u := fun u =>
    ((hF.diff1 _ (hch_mem u)).hasDerivAt).comp u (chart_hasDerivAt A0 B0 u)
  have hg2 : ∀ u, HasDerivAt g' (g'' u) u := by
    intro u
    have ha : HasDerivAt (fun v => deriv F (chart A0 B0 v))
        (deriv (deriv F) (chart A0 B0 u) * (2 * (B0 - A0) * u / (1 + u ^ 2) ^ 2)) u :=
      ((hF.diff2 _ (hch_mem u)).hasDerivAt).comp u (chart_hasDerivAt A0 B0 u)
    have hb := chart_deriv_hasDerivAt A0 B0 u
    have hmul := ha.mul hb
    have heq : deriv (deriv F) (chart A0 B0 u) * (2 * (B0 - A0) * u / (1 + u ^ 2) ^ 2) *
        (2 * (B0 - A0) * u / (1 + u ^ 2) ^ 2) +
        deriv F (chart A0 B0 u) * (2 * (B0 - A0) * (1 - 3 * u ^ 2) / (1 + u ^ 2) ^ 3) = g'' u := by
      unfold g''; ring
    rwa [heq] at hmul
  let K2 : ℝ := M2 * (b - a) ^ 2 + 6 * M1 * (b - a)
  have hK2_nn : 0 ≤ K2 := by
    have h1 := hF.hM1_nn; have h2 := hF.hM2_nn; have h3 : 0 ≤ b - a := sub_nonneg.mpr hab'
    unfold K2; positivity
  have hg2_bd : ∀ u, |g'' u| ≤ K2 := by
    intro u
    have hdiff : |B0 - A0| = b - a := end_diff_abs hab' x
    have h1 : |2 * (B0 - A0) * u / (1 + u ^ 2) ^ 2| ≤ b - a :=
      (chart_deriv_abs_le A0 B0 u).trans_eq hdiff
    have h2 : |2 * (B0 - A0) * (1 - 3 * u ^ 2) / (1 + u ^ 2) ^ 3| ≤ 6 * (b - a) :=
      (chart_deriv2_abs_le A0 B0 u).trans (by rw [hdiff])
    have hF1 := hF.bound1 _ (hch_mem u)
    have hF2 := hF.bound2 _ (hch_mem u)
    have hsq : (2 * (B0 - A0) * u / (1 + u ^ 2) ^ 2) ^ 2 ≤ (b - a) ^ 2 := by
      rw [← sq_abs (2 * (B0 - A0) * u / (1 + u ^ 2) ^ 2)]
      exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    calc |g'' u| ≤ |deriv (deriv F) (chart A0 B0 u) * (2 * (B0 - A0) * u / (1 + u ^ 2) ^ 2) ^ 2| +
            |deriv F (chart A0 B0 u) * (2 * (B0 - A0) * (1 - 3 * u ^ 2) / (1 + u ^ 2) ^ 3)| :=
          abs_add_le _ _
      _ = |deriv (deriv F) (chart A0 B0 u)| * (2 * (B0 - A0) * u / (1 + u ^ 2) ^ 2) ^ 2 +
            |deriv F (chart A0 B0 u)| * |2 * (B0 - A0) * (1 - 3 * u ^ 2) / (1 + u ^ 2) ^ 3| := by
          rw [abs_mul, abs_mul, abs_pow, sq_abs]
      _ ≤ M2 * (b - a) ^ 2 + M1 * (6 * (b - a)) :=
          add_le_add (mul_le_mul hF2 hsq (sq_nonneg _) hF.hM2_nn)
            (mul_le_mul hF1 h2 (abs_nonneg _) hF.hM1_nn)
      _ = K2 := by unfold K2; ring
  let CF := fieldConst a b M0 M1 M2
  have hCF_nn : 0 ≤ CF := fieldConst_nonneg hab' hF.hM0_nn hF.hM1_nn hF.hM2_nn
  have hlog_bd : ∀ t : ℝ, |g (s + t) + g (s - t) - 2 * g s| ≤ 4 * CF * log ‖Complex.I + (t : ℂ)‖ := by
    intro t
    have hmod := TraceMajorant.model_log t
    have hlog_nn : 0 ≤ log (1 + t ^ 2) := log_nonneg (by linarith [sq_nonneg t])
    have h2 : |g (s + t) + g (s - t) - 2 * g s| ≤ 2 * CF * log (1 + t ^ 2) := by
      rcases le_total (t ^ 2) 1 with ht | ht
      · have hsym := sym_diff_bound hK2_nn hg1 hg2 hg2_bd s t
        have hlow := one_sub_inv_le_log_of_pos (show 0 < 1 + t ^ 2 by positivity)
        have ht' : t ^ 2 / 2 ≤ 1 - (1 + t ^ 2)⁻¹ := by
          rw [le_sub_comm, inv_eq_one_div, div_le_iff₀ (by positivity)]
          nlinarith [mul_le_of_le_one_right (sq_nonneg t) ht]
        have hCF_ge : K2 ≤ CF := by
          unfold CF fieldConst K2
          have : 0 ≤ 2 * M0 / log 2 := div_nonneg (by linarith [hF.hM0_nn]) (log_pos (by norm_num)).le
          linarith
        calc |g (s + t) + g (s - t) - 2 * g s| ≤ K2 * t ^ 2 := hsym
          _ ≤ K2 * (2 * log (1 + t ^ 2)) := mul_le_mul_of_nonneg_left (by linarith) hK2_nn
          _ = 2 * K2 * log (1 + t ^ 2) := by ring
          _ ≤ 2 * CF * log (1 + t ^ 2) := by gcongr
      · have hl2 : 0 < log 2 := log_pos (by norm_num)
        have hlog2 : log 2 ≤ log (1 + t ^ 2) := log_le_log (by norm_num) (by linarith)
        have hM0_bd : |g (s + t) + g (s - t) - 2 * g s| ≤ 4 * M0 := by
          have ha := hF.bound0 _ (hch_mem (s + t))
          have hb := hF.bound0 _ (hch_mem (s - t))
          have hc := hF.bound0 _ (hch_mem s)
          rw [abs_le] at ha hb hc ⊢
          constructor <;> linarith
        have hCF_ge : 2 * M0 / log 2 ≤ CF := by
          unfold CF fieldConst
          have : 0 ≤ M2 * (b - a) ^ 2 + 6 * M1 * (b - a) := hK2_nn
          linarith
        calc |g (s + t) + g (s - t) - 2 * g s| ≤ 4 * M0 := hM0_bd
          _ = 2 * (2 * M0 / log 2) * log 2 := by field_simp [hl2.ne']; ring
          _ ≤ 2 * CF * log (1 + t ^ 2) := by
                have h2M : 0 ≤ 2 * M0 / log 2 := div_nonneg (by linarith [hF.hM0_nn]) hl2.le
                nlinarith
    rw [← hmod] at h2
    linarith
  -- Measurability and integrability of F on smoothLaw
  have hF_int : Integrable F (smoothLaw a b y x) :=
    integrable_of_continuousOn (smoothLaw_support hab') hF.continuousOn
  refine ⟨hF_int, ?_⟩
  let φ : ℂ → ℝ := fun u => F (smoothMap a b y x u)
  let Fext : ℝ → ℝ := fun t => F (clamp a b t)
  have hFext_meas : Measurable Fext := (continuous_comp_clamp hab' hF.continuousOn).measurable
  have hφ_eq : φ = fun u => Fext (smoothMap a b y x u) :=
    funext fun u => by simp only [φ, Fext, clamp_eq_self (smoothMap_mem_Icc hab' u)]
  have hφ_meas : Measurable φ := hφ_eq ▸ hFext_meas.comp (measurable_smoothMap a b y x)
  have hφ_bd : ∀ u : ℂ, |φ u| ≤ M0 := fun u => hF.bound0 _ (smoothMap_mem_Icc hab' u)
  have hφ_ci : CircleIntegrable φ 0 1 := circleIntegrable_of_bounded hφ_meas hφ_bd
  have hφconj_meas : Measurable (fun u => φ (conj u)) := hφ_meas.comp Complex.continuous_conj.measurable
  have hφconj_ci : CircleIntegrable (fun u => φ (conj u)) 0 1 :=
    circleIntegrable_of_bounded hφconj_meas fun u => hφ_bd (conj u)
  have hI_eq : (∫ w, F w ∂smoothLaw a b y x) = circleAverage φ 0 1 := by
    rw [smoothLaw, integral_map (measurable_smoothMap a b y x).aemeasurable hF_int.aestronglyMeasurable]
    exact TraceCircleMeasure.avg_circle 0 1 hφ_meas
  have hgs : g s = F x := by unfold g; rw [chart_paramS hab hx]
  let A_φ : TraceMajorant.Avg φ (circleAverage φ 0 1) := ⟨hφ_ci, rfl⟩
  let A_φc : TraceMajorant.Avg (fun u => φ (conj u)) (circleAverage φ 0 1) :=
    ⟨hφconj_ci, circleAverage_conj φ⟩
  let A_sym : TraceMajorant.Avg (fun u => φ u + φ (conj u) - 2 * F x)
      (2 * circleAverage φ 0 1 - 2 * F x) := by
    have h1 := (A_φ.add A_φc).add (TraceMajorant.Avg.const (-(2 * F x)))
    convert h1 using 1
    · ext u; ring
    · ring
  let A_rhs : TraceMajorant.Avg (fun u => (4 * CF) * cayleyLog Complex.I ((y : ℂ) * Complex.I) u)
      ((4 * CF) * log (1 + y)) :=
    (TraceMajorant.mean_model y hy0).scale (4 * CF)
  have hcod : ∀ᶠ u in TraceMajorant.Avg.onCircle,
      |φ u + φ (conj u) - 2 * F x| ≤
        (4 * CF) * cayleyLog Complex.I ((y : ℂ) * Complex.I) u := by
    have hv : (y : ℂ) * Complex.I ≠ 0 :=
      mul_ne_zero (Complex.ofReal_ne_zero.mpr hy0.ne') Complex.I_ne_zero
    filter_upwards [TraceMajorant.ae_cayley Complex.I ((y : ℂ) * Complex.I) hv,
      self_mem_codiscreteWithin (Metric.sphere (0 : ℂ) |(1 : ℝ)|),
      compl_singleton_mem_codiscreteWithin (-1 : ℂ)] with u h0 hsph hu1
    have hun : ‖u‖ = 1 := by simpa [mem_sphere_zero_iff_norm] using hsph
    have hu1' : u ≠ -1 := hu1
    have hcu1 : conj u ≠ -1 := by
      intro h
      apply hu1'
      have := congrArg (conj : ℂ → ℂ) h
      simpa using this
    have hφu : φ u = g (s + shiftVal y u) := by
      unfold φ g; rw [smoothMap, if_neg hu1']
    have hφcu : φ (conj u) = g (s - shiftVal y u) := by
      unfold φ g; rw [smoothMap, if_neg hcu1, shiftVal_conj hun hu1', ← sub_eq_add_neg]
    rw [hφu, hφcu, ← hgs, h0.2, ← shiftVal_ofReal hun hu1']
    exact hlog_bd (shiftVal y u)
  have hup : 2 * circleAverage φ 0 1 - 2 * F x ≤ (4 * CF) * log (1 + y) :=
    A_sym.le A_rhs (hcod.mono fun u hu => (abs_le.mp hu).2)
  have hlo : -(2 * circleAverage φ 0 1 - 2 * F x) ≤ (4 * CF) * log (1 + y) := by
    have hneg : TraceMajorant.Avg (fun u => -(φ u + φ (conj u) - 2 * F x))
        (-(2 * circleAverage φ 0 1 - 2 * F x)) := by
      convert A_sym.scale (-1) using 1 <;> [ext u; skip] <;> ring
    exact hneg.le A_rhs (hcod.mono fun u hu => by linarith [(abs_le.mp hu).1])
  have hlog_le : log (1 + y) ≤ y := by
    linarith [log_le_sub_one_of_pos (show 0 < 1 + y by positivity)]
  rw [hI_eq, abs_le]
  constructor <;> nlinarith

/-! ### Pointwise regularized minorant (7)/(C) -/

def regConst (a b M0 M1 M2 b0 : ℝ) : ℝ :=
  2 * Real.sqrt 2 * (fieldConst a b M0 M1 M2 + max 1 (arcConst a b) * max 0 (M0 - b0))

lemma regConst_nonneg {a b M0 M1 M2 b0 : ℝ} (hab : a ≤ b)
    (h0 : 0 ≤ M0) (h1 : 0 ≤ M1) (h2 : 0 ≤ M2) : 0 ≤ regConst a b M0 M1 M2 b0 := by
  have hfc := fieldConst_nonneg hab h0 h1 h2
  have hc : 0 ≤ max 1 (arcConst a b) := zero_le_one.trans (le_max_left _ _)
  unfold regConst
  positivity

theorem regularized_minorant {a b M0 M1 M2 : ℝ} (hab : 4 < b - a)
    (S : ι → Finset ℂ) (ell : ι → ℝ) (hell : ∀ i, 0 ≤ ell i)
    {F : ℝ → ℝ} (hF : C2Bound a b F M0 M1 M2)
    {A : Finset ι} {w : ι → ℝ} (hw : ∀ i ∈ A, 0 ≤ w i) {b0 : ℝ}
    (hd : ∀ x ∈ Set.Icc a b, (∀ i ∈ A, (x : ℂ) ∉ S i) →
      b0 + ∑ i ∈ A, w i * RootSplit.Circle.potential S ell i (x : ℂ) ≤ F x)
    {v : ℝ} (hv0 : 0 < v) (hv1 : v ≤ 1 / Real.sqrt 2)
    {x : ℝ} (hx : x ∈ Set.Icc a b) :
    b0 + ∑ i ∈ A, w i * cut S ell (v ^ 2) i (x : ℂ) ≤
      F x + regConst a b M0 M1 M2 b0 * v := by
  let y := Real.sqrt 2 * v
  have hy0 : 0 < y := mul_pos (Real.sqrt_pos.mpr (by norm_num)) hv0
  have hy1 : y ≤ 1 := by
    have hsq2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    calc y = Real.sqrt 2 * v := rfl
      _ ≤ Real.sqrt 2 * (1 / Real.sqrt 2) := mul_le_mul_of_nonneg_left hv1 hsq2.le
      _ = 1 := mul_one_div_cancel hsq2.ne'
  have hy2 : y ^ 2 / 2 = v ^ 2 := by
    unfold y; rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; ring
  let ν := smoothLaw a b y x
  have : IsProbabilityMeasure ν := inferInstance
  have : NullSingletonClass ν := smoothLaw_diffuse (by linarith) hy0
  have hpot_int : ∀ i : ι, Integrable (fun t : ℝ => RootSplit.Circle.potential S ell i (t : ℂ)) ν := by
    intro i
    unfold RootSplit.Circle.potential
    exact (integrable_const _).add (integrable_finsetSum _ fun z _ =>
      (smooth_potential_lower hab hx hy0 hy1 z).1)
  have hpot_lower : ∀ i : ι,
      cut S ell (v ^ 2) i (x : ℂ) - 2 * y * ((S i).card : ℝ) ≤
        ∫ t : ℝ, RootSplit.Circle.potential S ell i (t : ℂ) ∂ν := by
    intro i
    unfold RootSplit.Circle.potential cut
    rw [integral_add (integrable_const _) (integrable_finsetSum _ fun z _ =>
        (smooth_potential_lower hab hx hy0 hy1 z).1),
      integral_const, probReal_univ, one_smul,
      integral_finsetSum _ fun z _ => (smooth_potential_lower hab hx hy0 hy1 z).1]
    have hsum : ∑ z ∈ S i, (log (max (v ^ 2) ‖(x : ℂ) - z‖) - 2 * y) ≤
        ∑ z ∈ S i, ∫ t : ℝ, log ‖(t : ℂ) - z‖ ∂ν := by
      refine Finset.sum_le_sum fun z _ => ?_
      rw [← hy2]
      exact (smooth_potential_lower hab hx hy0 hy1 z).2
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at hsum
    linarith
  have hae_roots : ∀ᵐ t : ℝ ∂ν, ∀ i ∈ A, (t : ℂ) ∉ S i := by
    refine (eventually_all_finset A).mpr fun i _ => ?_
    rw [ae_iff]
    have hpre : {t : ℝ | ¬ (t : ℂ) ∉ S i} = Complex.ofReal ⁻¹' (S i : Set ℂ) := by ext t; simp
    rw [hpre]
    exact ((S i).finite_toSet.preimage Complex.ofReal_injective.injOn).measure_zero ν
  have hae : ∀ᵐ t : ℝ ∂ν,
      b0 + ∑ i ∈ A, w i * RootSplit.Circle.potential S ell i (t : ℂ) ≤ F t := by
    filter_upwards [smoothLaw_support (by linarith : a ≤ b), hae_roots] with t ht hr
    exact hd t ht hr
  have hsum_int : Integrable (fun t : ℝ => ∑ i ∈ A, w i * RootSplit.Circle.potential S ell i (t : ℂ)) ν :=
    integrable_finsetSum A fun i _ => (hpot_int i).const_mul (w i)
  have hfb := smooth_field_bound (by linarith) hx hy0 hF
  have hmono := integral_mono_ae ((integrable_const b0).add hsum_int) hfb.1 hae
  dsimp only [Pi.add_apply] at hmono
  rw [integral_add (integrable_const _) hsum_int, integral_const, probReal_univ, one_smul,
    integral_finsetSum A fun i _ => (hpot_int i).const_mul (w i)] at hmono
  simp_rw [integral_const_mul] at hmono
  have hF_up : (∫ t, F t ∂ν) ≤ F x + 2 * fieldConst a b M0 M1 M2 * y :=
    by linarith [(abs_le.mp hfb.2).2]
  have hbudget := complexity_budget hab S ell hell (M := M0)
    (fun t ht => (abs_le.mp (hF.bound0 t ht)).2) hw hd
  have hdeg_le : ∑ i ∈ A, w i * ((S i).card : ℝ) ≤
      max 1 (arcConst a b) * max 0 (M0 - b0) := by
    have h1 : ∑ i ∈ A, w i * ((S i).card : ℝ) ≤ ∑ i ∈ A, w i * complexity S ell i := by
      refine Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ?_ (hw i hi)
      unfold complexity
      have : 0 ≤ ∑ z ∈ S i, log⁺ ‖z‖ := Finset.sum_nonneg fun _ _ => posLog_nonneg
      linarith [hell i]
    have hC : 0 ≤ max 1 (arcConst a b) := zero_le_one.trans (le_max_left _ _)
    exact h1.trans (hbudget.trans (mul_le_mul_of_nonneg_left (le_max_right 0 (M0 - b0)) hC))
  have hsum_low : ∑ i ∈ A, w i * cut S ell (v ^ 2) i (x : ℂ) -
      2 * y * ∑ i ∈ A, w i * ((S i).card : ℝ) ≤
      ∑ i ∈ A, w i * ∫ t : ℝ, RootSplit.Circle.potential S ell i (t : ℂ) ∂ν := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun i hi => ?_
    have := mul_le_mul_of_nonneg_left (hpot_lower i) (hw i hi)
    linarith
  have hloss : 2 * y * ∑ i ∈ A, w i * ((S i).card : ℝ) ≤
      2 * y * (max 1 (arcConst a b) * max 0 (M0 - b0)) :=
    mul_le_mul_of_nonneg_left hdeg_le (by positivity)
  have hreg : 2 * fieldConst a b M0 M1 M2 * y +
      2 * y * (max 1 (arcConst a b) * max 0 (M0 - b0)) =
      regConst a b M0 M1 M2 b0 * v := by
    unfold regConst y; ring
  linarith

/-! ### Integrated smoothing of a measure in P and linear energy rate when λ₀ < λ -/

def smoothMeasure (a b y : ℝ) (μ : Measure ℝ) : Measure ℝ :=
  (μ.prod (TraceCircleMeasure.ω 0 1)).map (fun p => smoothMap a b y p.1 p.2)

lemma smoothMeasure_prob {a b y : ℝ} {μ : Measure ℝ} [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (smoothMeasure a b y μ) :=
  Measure.isProbabilityMeasure_map (measurable_smoothMap_uncurry a b y).aemeasurable

lemma smoothMeasure_support {a b y : ℝ} (hab : a ≤ b) {μ : Measure ℝ} :
    ∀ᵐ w ∂smoothMeasure a b y μ, w ∈ Set.Icc a b :=
  (ae_map_iff (measurable_smoothMap_uncurry a b y).aemeasurable measurableSet_Icc).mpr
    (Eventually.of_forall fun p => smoothMap_mem_Icc hab p.2)

lemma smoothMeasure_diffuse {a b y : ℝ} (hab : a < b) (hy : 0 < y)
    {μ : Measure ℝ} [IsProbabilityMeasure μ] :
    NullSingletonClass (smoothMeasure a b y μ) := by
  constructor
  intro w
  rw [smoothMeasure, Measure.map_apply (measurable_smoothMap_uncurry a b y)
    (measurableSet_singleton w),
    Measure.prod_apply ((measurable_smoothMap_uncurry a b y) (measurableSet_singleton w))]
  have hzero : ∀ x : ℝ, (TraceCircleMeasure.ω 0 1)
      (Prod.mk x ⁻¹' ((fun p : ℝ × ℂ => smoothMap a b y p.1 p.2) ⁻¹' {w})) = 0 := by
    intro x
    have hpre : Prod.mk x ⁻¹' ((fun p : ℝ × ℂ => smoothMap a b y p.1 p.2) ⁻¹' {w}) =
        smoothMap a b y x ⁻¹' {w} := rfl
    rw [hpre]
    have hdiff := (smoothLaw_diffuse (a := a) (b := b) (y := y) (x := x) hab hy).measure_singleton w
    rwa [smoothLaw, Measure.map_apply (measurable_smoothMap a b y x)
      (measurableSet_singleton w)] at hdiff
  simp [hzero]

lemma smoothMeasure_log_integrable_and_lower {a b y : ℝ} (hab : 4 < b - a)
    (hy0 : 0 < y) (hy1 : y ≤ 1) {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hsupp : ∀ᵐ x ∂μ, x ∈ Set.Icc a b) (z : ℂ) :
    Integrable (fun w : ℝ => log ‖(w : ℂ) - z‖) (smoothMeasure a b y μ) ∧
    (∫ w : ℝ, |log ‖(w : ℂ) - z‖| ∂smoothMeasure a b y μ) ≤
      2 * log (max 1 (max |a| |b| + ‖z‖)) - (log (y ^ 2 / 2) - 2 * y) ∧
    (∫ x : ℝ, log (max (y ^ 2 / 2) ‖(x : ℂ) - z‖) - 2 * y ∂μ) ≤
      ∫ w : ℝ, log ‖(w : ℂ) - z‖ ∂smoothMeasure a b y μ := by
  have hab' : a ≤ b := by linarith
  let M : ℝ := max 1 (max |a| |b| + ‖z‖)
  have hM1 : 1 ≤ M := le_max_left _ _
  have hlogM : 0 ≤ log M := log_nonneg hM1
  have hupper : ∀ w ∈ Set.Icc a b, log ‖(w : ℂ) - z‖ ≤ log M := by
    intro w hw
    by_cases h0 : (w : ℂ) - z = 0
    · rw [h0, norm_zero, log_zero]; exact hlogM
    · apply Real.log_le_log (norm_pos_iff.mpr h0)
      have hwM : |w| ≤ max |a| |b| := by
        rw [abs_le]
        exact ⟨by linarith [neg_abs_le a, le_max_left |a| |b|, hw.1],
          hw.2.trans ((le_abs_self b).trans (le_max_right |a| |b|))⟩
      calc ‖(w : ℂ) - z‖ ≤ ‖(w : ℂ)‖ + ‖z‖ := norm_sub_le _ _
        _ = |w| + ‖z‖ := by rw [Complex.norm_real, Real.norm_eq_abs]
        _ ≤ max |a| |b| + ‖z‖ := by linarith
        _ ≤ M := le_max_right _ _
  let f : ℝ × ℂ → ℝ := fun p => log ‖((smoothMap a b y p.1 p.2 : ℝ) : ℂ) - z‖
  have hlog_meas : Measurable (fun w : ℝ => log ‖(w : ℂ) - z‖) := by fun_prop
  have hf_meas : Measurable f := hlog_meas.comp (measurable_smoothMap_uncurry a b y)
  have hfiber_int : ∀ᵐ x ∂μ, Integrable (fun u => f (x, u)) (TraceCircleMeasure.ω 0 1) := by
    filter_upwards [hsupp] with x hx
    have h1 := (smooth_potential_lower hab hx hy0 hy1 z).1
    rwa [smoothLaw, integrable_map_measure hlog_meas.aestronglyMeasurable
      (measurable_smoothMap a b y x).aemeasurable] at h1
  have hfiber_norm : ∀ᵐ x ∂μ,
      (∫ u, ‖f (x, u)‖ ∂TraceCircleMeasure.ω 0 1) ≤ 2 * log M - (log (y ^ 2 / 2) - 2 * y) := by
    filter_upwards [hsupp] with x hx
    have hlow := (smooth_potential_lower hab hx hy0 hy1 z).2
    have heq : (∫ u, f (x, u) ∂TraceCircleMeasure.ω 0 1) =
        ∫ w, log ‖(w : ℂ) - z‖ ∂smoothLaw a b y x :=
      (integral_map (measurable_smoothMap a b y x).aemeasurable hlog_meas.aestronglyMeasurable).symm
    have hint_u : Integrable (fun u => f (x, u)) (TraceCircleMeasure.ω 0 1) := by
      have h1 := (smooth_potential_lower hab hx hy0 hy1 z).1
      rwa [smoothLaw, integrable_map_measure hlog_meas.aestronglyMeasurable
        (measurable_smoothMap a b y x).aemeasurable] at h1
    have hpt : ∀ u : ℂ, ‖f (x, u)‖ ≤ 2 * log M - f (x, u) := by
      intro u
      have hu := hupper (smoothMap a b y x u) (smoothMap_mem_Icc hab' u)
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> linarith
    have hmono := integral_mono hint_u.norm ((integrable_const (2 * log M)).sub hint_u) hpt
    dsimp only [Pi.sub_apply] at hmono
    rw [integral_sub (integrable_const _) hint_u, integral_const, probReal_univ, one_smul, heq] at hmono
    have hlog_ge : log (y ^ 2 / 2) - 2 * y ≤ ∫ w, log ‖(w : ℂ) - z‖ ∂smoothLaw a b y x := by
      have := Real.log_le_log (by positivity : 0 < y ^ 2 / 2) (le_max_left (y ^ 2 / 2) ‖(x : ℂ) - z‖)
      linarith
    linarith
  have hf_prod_int : Integrable f (μ.prod (TraceCircleMeasure.ω 0 1)) := by
    rw [integrable_prod_iff hf_meas.aestronglyMeasurable]
    refine ⟨hfiber_int, ?_⟩
    refine (integrable_const (2 * log M - (log (y ^ 2 / 2) - 2 * y))).mono'
      hf_meas.aestronglyMeasurable.norm.integral_prod_right' ?_
    filter_upwards [hfiber_norm] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    exact hx
  have h_int : Integrable (fun w : ℝ => log ‖(w : ℂ) - z‖) (smoothMeasure a b y μ) := by
    rw [smoothMeasure, integrable_map_measure hlog_meas.aestronglyMeasurable
      (measurable_smoothMap_uncurry a b y).aemeasurable]
    exact hf_prod_int
  refine ⟨h_int, ?_, ?_⟩
  · have hmeas_abs : Measurable (fun w : ℝ => |log ‖(w : ℂ) - z‖|) :=
      continuous_abs.measurable.comp hlog_meas
    rw [smoothMeasure, integral_map (measurable_smoothMap_uncurry a b y).aemeasurable
      hmeas_abs.aestronglyMeasurable]
    have hnorm_eq : (fun p : ℝ × ℂ => |f p|) = (fun p : ℝ × ℂ => ‖f p‖) := rfl
    change (∫ p, |f p| ∂μ.prod (TraceCircleMeasure.ω 0 1)) ≤ _
    rw [hnorm_eq, integral_prod _ hf_prod_int.norm]
    calc (∫ x, ∫ u, ‖f (x, u)‖ ∂TraceCircleMeasure.ω 0 1 ∂μ)
        ≤ ∫ _x, (2 * log M - (log (y ^ 2 / 2) - 2 * y)) ∂μ :=
          integral_mono_ae hf_prod_int.norm.integral_prod_left (integrable_const _) hfiber_norm
      _ = 2 * log M - (log (y ^ 2 / 2) - 2 * y) := by rw [integral_const, probReal_univ, one_smul]
  · rw [smoothMeasure, integral_map (measurable_smoothMap_uncurry a b y).aemeasurable
      hlog_meas.aestronglyMeasurable]
    change _ ≤ ∫ p, f p ∂μ.prod (TraceCircleMeasure.ω 0 1)
    rw [integral_prod _ hf_prod_int]
    have hcut_int : Integrable (fun x : ℝ => log (max (y ^ 2 / 2) ‖(x : ℂ) - z‖) - 2 * y) μ := by
      have hc : ContinuousOn (fun x : ℝ => log (max (y ^ 2 / 2) ‖(x : ℂ) - z‖) - 2 * y) (Set.Icc a b) := by
        have hcont : Continuous (fun x : ℝ => log (max (y ^ 2 / 2) ‖(x : ℂ) - z‖) - 2 * y) :=
          ((continuous_const.max (Complex.continuous_ofReal.sub continuous_const).norm).log
            fun _ => (lt_max_of_lt_left (by positivity)).ne').sub continuous_const
        exact hcont.continuousOn
      exact integrable_of_continuousOn hsupp hc
    refine integral_mono_ae hcut_int hf_prod_int.integral_prod_left ?_
    filter_upwards [hsupp] with x hx
    have heq : (∫ u, f (x, u) ∂TraceCircleMeasure.ω 0 1) =
        ∫ w, log ‖(w : ℂ) - z‖ ∂smoothLaw a b y x :=
      (integral_map (measurable_smoothMap a b y x).aemeasurable hlog_meas.aestronglyMeasurable).symm
    rw [heq]
    exact (smooth_potential_lower hab hx hy0 hy1 z).2

lemma smoothMeasure_finiteLog {a b y : ℝ} (hab : 4 < b - a) (hy0 : 0 < y) (hy1 : y ≤ 1)
    {μ : Measure ℝ} [IsProbabilityMeasure μ] (hsupp : ∀ᵐ x ∂μ, x ∈ Set.Icc a b) :
    TraceGood.finiteLog (smoothMeasure a b y μ) := by
  have hab' : a ≤ b := by linarith
  have : IsProbabilityMeasure (smoothMeasure a b y μ) := smoothMeasure_prob
  let ν := smoothMeasure a b y μ
  have hmeas : Measurable (fun u : ℝ × ℝ => log |u.1 - u.2|) := by fun_prop
  rw [TraceGood.finiteLog, integrable_prod_iff hmeas.aestronglyMeasurable]
  let B : ℝ := 2 * log (max 1 (2 * max |a| |b|)) - (log (y ^ 2 / 2) - 2 * y)
  have hbound : ∀ x ∈ Set.Icc a b,
      Integrable (fun w : ℝ => log |x - w|) ν ∧ (∫ w : ℝ, |log (|x - w|)| ∂ν) ≤ B := by
    intro x hx
    have hxM : |x| ≤ max |a| |b| := by
      rw [abs_le]
      exact ⟨by linarith [neg_abs_le a, le_max_left |a| |b|, hx.1],
        hx.2.trans ((le_abs_self b).trans (le_max_right |a| |b|))⟩
    have h1 := smoothMeasure_log_integrable_and_lower hab hy0 hy1 hsupp (x : ℂ)
    have heq : ∀ w : ℝ, log ‖(w : ℂ) - (x : ℂ)‖ = log |x - w| := by
      intro w
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
    refine ⟨by simpa [heq] using h1.1, ?_⟩
    have h2 : (∫ w : ℝ, |log (|x - w|)| ∂ν) ≤
        2 * log (max 1 (max |a| |b| + ‖(x : ℂ)‖)) - (log (y ^ 2 / 2) - 2 * y) := by
      simpa [heq] using h1.2.1
    have h3 : max 1 (max |a| |b| + ‖(x : ℂ)‖) ≤ max 1 (2 * max |a| |b|) := by
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact max_le_max_left 1 (by linarith)
    have h4 := Real.log_le_log (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) h3
    linarith
  refine ⟨(smoothMeasure_support hab').mono fun x hx => (hbound x hx).1, ?_⟩
  refine (integrable_const B).mono' hmeas.aestronglyMeasurable.norm.integral_prod_right' ?_
  filter_upwards [smoothMeasure_support hab'] with x hx
  rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
  simpa [Real.norm_eq_abs] using (hbound x hx).2

/-- If `valP < valK`, there exists a finite-energy measure in `FeasibleP` with
mean strictly below `valK`, giving a linear upper bound `I(μ) ≤ C * δ` on near-minimizers. -/
theorem linear_rate_of_gap {a b M0 M1 M2 : ℝ} (hab : 4 < b - a)
    (S : ι → Finset ℂ) (ell : ι → ℝ) (hell : ∀ i, 0 ≤ ell i)
    {F : ℝ → ℝ} (hF : C2Bound a b F M0 M1 M2)
    (hgap : valP a b S ell F < valK a b S ell F) :
    ∃ C : ℝ, 0 < C ∧ ∀ (μ : Measure ℝ) (δ : ℝ),
      FeasibleK a b S ell μ → 0 ≤ δ →
      (∫ x, F x ∂μ) ≤ valK a b S ell F + δ →
      TraceEmbedding.energy μ ≤ C * δ := by
  have hab' : a ≤ b := by linarith
  obtain ⟨μ0, hP0, hval0⟩ := attains_P hab S ell hell hF.continuousOn
  have := hP0.1
  let γ : ℝ := (valK a b S ell F - valP a b S ell F) / 2
  have hγ : 0 < γ := by unfold γ; linarith
  let cJ : ℝ := log (scale a b)
  have hcJ : 0 < cJ := log_scale_pos hab
  let CF : ℝ := fieldConst a b M0 M1 M2
  have hCF : 0 ≤ CF := fieldConst_nonneg hab' hF.hM0_nn hF.hM1_nn hF.hM2_nn
  let D : ℝ := 2 * CF + 4 * M0 / cJ + 1
  have hD : 0 < D := by
    have : 0 ≤ 4 * M0 / cJ := div_nonneg (by linarith [hF.hM0_nn]) hcJ.le
    unfold D; linarith
  let y : ℝ := min 1 (γ / D)
  have hy0 : 0 < y := lt_min zero_lt_one (div_pos hγ hD)
  have hy1 : y ≤ 1 := min_le_left _ _
  have hyD : y * D ≤ γ := (mul_le_mul_of_nonneg_right (min_le_right 1 (γ / D)) hD.le).trans_eq
    (div_mul_cancel₀ γ hD.ne')
  let μy := smoothMeasure a b y μ0
  have : IsProbabilityMeasure μy := smoothMeasure_prob
  have : NullSingletonClass μy := smoothMeasure_diffuse (by linarith) hy0
  have hfl_y : TraceGood.finiteLog μy := smoothMeasure_finiteLog hab hy0 hy1 hP0.2.1
  let α : ℝ := 2 * y / cJ
  have hα0 : 0 < α := div_pos (by positivity) hcJ
  let t0 : ℝ := α / (1 + α)
  have ht0_0 : 0 ≤ t0 := div_nonneg hα0.le (by linarith)
  have ht0_1 : t0 ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
  let ν := mix t0 μy (arcsine a b)
  have hν_prob : IsProbabilityMeasure ν := mix_prob ht0_0 ht0_1
  have : NullSingletonClass (arcsine a b) := arcsine_diffuse hab
  have hν_diff : NullSingletonClass ν := mix_diffuse
  have hν_supp : ∀ᵐ x ∂ν, x ∈ Set.Icc a b :=
    mix_ae (smoothMeasure_support hab') (arcsine_support hab)
  have hν_fl : TraceGood.finiteLog ν :=
    (convex_energy ht0_0 ht0_1 (smoothMeasure_support hab') (arcsine_support hab)
      hfl_y (arcsine_finiteLog_and_energy hab).1).1
  have hν_P : FeasibleP a b S ell ν := by
    refine ⟨hν_prob, hν_supp, fun i => ?_⟩
    have hzero : ∀ᵐ (x : ℝ) ∂ν, (x : ℂ) ∉ S i := by
      rw [ae_iff]
      have hpre : {x : ℝ | ¬ (x : ℂ) ∉ S i} = Complex.ofReal ⁻¹' (S i : Set ℂ) := by ext x; simp
      rw [hpre]
      exact ((S i).finite_toSet.preimage Complex.ofReal_injective.injOn).measure_zero ν
    have hint_y : Integrable (fun w : ℝ => RootSplit.Circle.potential S ell i (w : ℂ)) μy := by
      unfold RootSplit.Circle.potential
      exact (integrable_const _).add (integrable_finsetSum _ fun z _ =>
        (smoothMeasure_log_integrable_and_lower hab hy0 hy1 hP0.2.1 z).1)
    have hint_arc := (arcsine_mem_K hab S ell hell).1.2.2 i |>.2.1
    refine ⟨hzero, mix_integrable hint_y hint_arc, ?_⟩
    rw [mix_integral ht0_0 ht0_1 hint_y hint_arc]
    have hy_pot : -(2 * y * ((S i).card : ℝ)) ≤
        ∫ w : ℝ, RootSplit.Circle.potential S ell i (w : ℂ) ∂μy := by
      obtain ⟨hz0, hint0, hge0⟩ := hP0.2.2 i
      unfold RootSplit.Circle.potential at hint0 hge0 ⊢
      rw [integral_add (integrable_const _) (integrable_finsetSum _ fun z _ =>
          (smoothMeasure_log_integrable_and_lower hab hy0 hy1 hP0.2.1 z).1),
        integral_const, probReal_univ, one_smul,
        integral_finsetSum _ fun z _ =>
          (smoothMeasure_log_integrable_and_lower hab hy0 hy1 hP0.2.1 z).1]
      have hcut_ge : ∫ x : ℝ, ell i + ∑ z ∈ S i, log ‖(x : ℂ) - z‖ ∂μ0 ≤
          ell i + ∑ z ∈ S i, ∫ x : ℝ, log (max (y ^ 2 / 2) ‖(x : ℂ) - z‖) ∂μ0 := by
        have hcut_int : ∀ z ∈ S i, Integrable (fun x : ℝ => log (max (y ^ 2 / 2) ‖(x : ℂ) - z‖)) μ0 := by
          intro z _
          have hcont : Continuous (fun x : ℝ => log (max (y ^ 2 / 2) ‖(x : ℂ) - z‖)) :=
            (continuous_const.max (Complex.continuous_ofReal.sub continuous_const).norm).log
              fun _ => (lt_max_of_lt_left (by positivity)).ne'
          exact integrable_of_continuousOn hP0.2.1 hcont.continuousOn
        have hmono := integral_mono_ae hint0 ((integrable_const _).add (integrable_finsetSum _ hcut_int))
          (hz0.mono fun x hx => by
            dsimp only [Pi.add_apply]
            apply add_le_add_right
            refine Finset.sum_le_sum fun z hz => ?_
            have hne : (x : ℂ) - z ≠ 0 := sub_ne_zero.mpr fun h => hx (h ▸ hz)
            exact Real.log_le_log (norm_pos_iff.mpr hne) (le_max_right _ _))
        dsimp only [Pi.add_apply] at hmono
        rw [integral_add (integrable_const _) (integrable_finsetSum _ hcut_int),
          integral_const, probReal_univ, one_smul, integral_finsetSum _ hcut_int] at hmono
        exact hmono
      have hsum_low : ∑ z ∈ S i, (∫ x : ℝ, log (max (y ^ 2 / 2) ‖(x : ℂ) - z‖) ∂μ0 - 2 * y) ≤
          ∑ z ∈ S i, ∫ w : ℝ, log ‖(w : ℂ) - z‖ ∂μy := by
        refine Finset.sum_le_sum fun z _ => ?_
        have hlow := (smoothMeasure_log_integrable_and_lower hab hy0 hy1 hP0.2.1 z).2.2
        have hcut_int : Integrable (fun x : ℝ => log (max (y ^ 2 / 2) ‖(x : ℂ) - z‖)) μ0 := by
          have hcont : Continuous (fun x : ℝ => log (max (y ^ 2 / 2) ‖(x : ℂ) - z‖)) :=
            (continuous_const.max (Complex.continuous_ofReal.sub continuous_const).norm).log
              fun _ => (lt_max_of_lt_left (by positivity)).ne'
          exact integrable_of_continuousOn hP0.2.1 hcont.continuousOn
        rw [integral_sub hcut_int (integrable_const _), integral_const, probReal_univ, one_smul] at hlow
        exact hlow
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at hsum_low
      linarith
    have harc_pot : cJ * ((S i).card : ℝ) ≤
        ∫ w : ℝ, RootSplit.Circle.potential S ell i (w : ℂ) ∂arcsine a b := by
      unfold RootSplit.Circle.potential
      rw [integral_add (integrable_const _) (integrable_finsetSum _ fun z _ => (arcsine_linear hab z).1),
        integral_const, probReal_univ, one_smul,
        integral_finsetSum _ fun z _ => (arcsine_linear hab z).1]
      have hsum : ∑ _z ∈ S i, cJ ≤ ∑ z ∈ S i, ∫ w : ℝ, log ‖(w : ℂ) - z‖ ∂arcsine a b :=
        Finset.sum_le_sum fun z _ => arcsine_linear_lower hab z
      rw [Finset.sum_const, nsmul_eq_mul] at hsum
      linarith [hell i]
    have h1t : 1 - t0 = 1 / (1 + α) := by unfold t0; field_simp [show (1 + α : ℝ) ≠ 0 by linarith]; ring
    have hcomb : (1 - t0) * -(2 * y * ((S i).card : ℝ)) + t0 * (cJ * ((S i).card : ℝ)) = 0 := by
      rw [h1t]; unfold t0 α
      field_simp [hcJ.ne', show (1 + 2 * y / cJ : ℝ) ≠ 0 by positivity]
      ring
    nlinarith [sub_nonneg.mpr ht0_1]
  have hν_F : (∫ x, F x ∂ν) ≤ valK a b S ell F - γ := by
    have hF_y : Integrable F μy := integrable_of_continuousOn (smoothMeasure_support hab') hF.continuousOn
    have hF_arc : Integrable F (arcsine a b) :=
      integrable_of_continuousOn (arcsine_support hab) hF.continuousOn
    rw [mix_integral ht0_0 ht0_1 hF_y hF_arc]
    have hμy_le : (∫ x, F x ∂μy) ≤ (∫ x, F x ∂μ0) + 2 * CF * y := by
      let Fext : ℝ → ℝ := fun t => F (clamp a b t)
      have hFext_meas : Measurable Fext := (continuous_comp_clamp hab' hF.continuousOn).measurable
      have hFext_eq : ∀ w ∈ Set.Icc a b, Fext w = F w := fun w hw => by
        simp only [Fext, clamp_eq_self hw]
      have hmeas_prod : Measurable (fun p : ℝ × ℂ => Fext (smoothMap a b y p.1 p.2)) :=
        hFext_meas.comp (measurable_smoothMap_uncurry a b y)
      have hint_prod : Integrable (fun p : ℝ × ℂ => Fext (smoothMap a b y p.1 p.2))
          (μ0.prod (TraceCircleMeasure.ω 0 1)) := by
        refine (integrable_const M0).mono' hmeas_prod.aestronglyMeasurable
          (Eventually.of_forall fun p => ?_)
        rw [hFext_eq _ (smoothMap_mem_Icc hab' p.2), Real.norm_eq_abs]
        exact hF.bound0 _ (smoothMap_mem_Icc hab' p.2)
      have hmap_eq : (∫ x, F x ∂μy) =
          ∫ p : ℝ × ℂ, Fext (smoothMap a b y p.1 p.2) ∂(μ0.prod (TraceCircleMeasure.ω 0 1)) := by
        rw [integral_congr_ae ((smoothMeasure_support hab').mono fun w hw => (hFext_eq w hw).symm)]
        exact integral_map (measurable_smoothMap_uncurry a b y).aemeasurable hFext_meas.aestronglyMeasurable
      rw [hmap_eq, integral_prod _ hint_prod]
      have hF0_int : Integrable F μ0 := integrable_of_continuousOn hP0.2.1 hF.continuousOn
      have hmono := integral_mono_ae hint_prod.integral_prod_left (hF0_int.add (integrable_const (2 * CF * y)))
        (hP0.2.1.mono fun x hx => by
          have hfb := smooth_field_bound (by linarith) hx hy0 hF
          have hinner : (∫ u, Fext (smoothMap a b y x u) ∂TraceCircleMeasure.ω 0 1) =
              ∫ w, F w ∂smoothLaw a b y x := by
            rw [integral_congr_ae ((smoothLaw_support hab').mono fun w hw => (hFext_eq w hw).symm),
              smoothLaw, integral_map (measurable_smoothMap a b y x).aemeasurable hFext_meas.aestronglyMeasurable]
          dsimp only [Pi.add_apply]
          rw [hinner]
          linarith [(abs_le.mp hfb.2).2])
      dsimp only [Pi.add_apply] at hmono
      rw [integral_add hF0_int (integrable_const _), integral_const, probReal_univ, one_smul] at hmono
      exact hmono
    have harc_le : (∫ x, F x ∂arcsine a b) ≤ M0 := by
      calc (∫ x, F x ∂arcsine a b) ≤ ∫ _x, M0 ∂arcsine a b :=
            integral_mono_ae hF_arc (integrable_const M0)
              ((arcsine_support hab).mono fun x hx => (abs_le.mp (hF.bound0 x hx)).2)
        _ = M0 := by rw [integral_const, probReal_univ, one_smul]
    have hμ0_ge : -M0 ≤ ∫ x, F x ∂μ0 := by
      calc -M0 = ∫ _x, -M0 ∂μ0 := by rw [integral_const, probReal_univ, one_smul]
        _ ≤ ∫ x, F x ∂μ0 :=
            integral_mono_ae (integrable_const (-M0)) (integrable_of_continuousOn hP0.2.1 hF.continuousOn)
              (hP0.2.1.mono fun x hx => (abs_le.mp (hF.bound0 x hx)).1)
    have ht0_le : t0 ≤ α := by
      unfold t0
      exact div_le_self hα0.le (by linarith)
    have hdiff_le : (1 - t0) * (∫ x, F x ∂μy) + t0 * (∫ x, F x ∂arcsine a b) ≤
        (∫ x, F x ∂μ0) + 2 * CF * y + t0 * (2 * M0) := by
      have h1 : (1 - t0) * ((∫ x, F x ∂μ0) + 2 * CF * y) + t0 * M0 =
          (∫ x, F x ∂μ0) + (1 - t0) * (2 * CF * y) + t0 * (M0 - ∫ x, F x ∂μ0) := by ring
      have h2 : (1 - t0) * (2 * CF * y) ≤ 2 * CF * y :=
        mul_le_of_le_one_left (by positivity) (by linarith)
      have h3 : t0 * (M0 - ∫ x, F x ∂μ0) ≤ t0 * (2 * M0) :=
        mul_le_mul_of_nonneg_left (by linarith) ht0_0
      nlinarith [sub_nonneg.mpr ht0_1]
    have hαM : t0 * (2 * M0) ≤ (4 * M0 / cJ) * y := by
      have h1 : t0 * (2 * M0) ≤ α * (2 * M0) := mul_le_mul_of_nonneg_right ht0_le (by linarith [hF.hM0_nn])
      have h2 : α * (2 * M0) = (4 * M0 / cJ) * y := by unfold α; ring
      linarith
    have hD_eq : 2 * CF * y + (4 * M0 / cJ) * y ≤ y * D := by unfold D; nlinarith
    rw [hval0] at hdiff_le
    unfold γ at hyD ⊢
    linarith
  -- Now derive the linear energy bound using convex_energy
  let C : ℝ := (1 + |TraceEmbedding.energy ν|) / γ
  have hC : 0 < C := div_pos (by positivity) hγ
  refine ⟨C, hC, ?_⟩
  intro μ δ hKμ hδ hFμ
  let E := TraceEmbedding.energy μ
  by_cases hE0 : E ≤ 0
  · exact hE0.trans (mul_nonneg hC.le hδ)
  push Not at hE0
  have := hKμ.1.1
  have := hKμ.2.1
  let denom := E + 1 + |TraceEmbedding.energy ν|
  have hden : 0 < denom := by unfold denom; positivity
  let t : ℝ := E / denom
  have ht0 : 0 ≤ t := div_nonneg hE0.le hden.le
  have ht1 : t ≤ 1 := (div_le_one hden).mpr (by unfold denom; linarith [abs_nonneg (TraceEmbedding.energy ν)])
  obtain ⟨hfl_m, hgap_m, hen_m⟩ := convex_energy ht0 ht1 hKμ.1.2.1 hν_supp hKμ.2.2.1 hν_fl
  have hmix_K : FeasibleK a b S ell (mix t μ ν) := by
    refine ⟨mix_feasibleP ht0 ht1 hKμ.1 hν_P, mix_diffuse, hfl_m, ?_⟩
    rw [hen_m]
    have hgap_term : 0 ≤ t * (1 - t) * LogKernel.gap (emb μ) (emb ν) :=
      mul_nonneg (mul_nonneg ht0 (sub_nonneg.mpr ht1)) hgap_m
    have hlin : 0 ≤ (1 - t) * E + t * TraceEmbedding.energy ν := by
      have h1 : (1 - t) * E + t * TraceEmbedding.energy ν =
          (E * (1 + |TraceEmbedding.energy ν| + TraceEmbedding.energy ν)) / denom := by
        unfold t denom; field_simp [hden.ne']; ring
      rw [h1]
      exact div_nonneg (mul_nonneg hE0.le (by linarith [neg_abs_le (TraceEmbedding.energy ν)])) hden.le
    linarith
  have hval_ge : valK a b S ell F ≤ ∫ x, F x ∂mix t μ ν :=
    csInf_le (bddBelow_K hab S ell hF.continuousOn) ⟨mix t μ ν, hmix_K, rfl⟩
  rw [mix_integral ht0 ht1 (integrable_of_continuousOn hKμ.1.2.1 hF.continuousOn)
    (integrable_of_continuousOn hν_supp hF.continuousOn)] at hval_ge
  have hstep : t * γ ≤ (1 - t) * δ := by
    nlinarith [sub_nonneg.mpr ht1]
  have h1t : 1 - t = (1 + |TraceEmbedding.energy ν|) / denom := by
    unfold t denom; field_simp [hden.ne']; ring
  rw [h1t] at hstep
  have hmul := mul_le_mul_of_nonneg_right hstep hden.le
  rw [show t * γ * denom = E * γ by unfold t; field_simp [hden.ne'],
    show (1 + |TraceEmbedding.energy ν|) / denom * δ * denom = (1 + |TraceEmbedding.energy ν|) * δ by
      field_simp [hden.ne']] at hmul
  change E ≤ ((1 + |TraceEmbedding.energy ν|) / γ) * δ
  rw [div_mul_eq_mul_div, le_div_iff₀ hγ]
  linarith

/-! ### Unconditional Theorem 2 on [a, b] -/

lemma emb_target_of_minimizer {a b M0 M1 M2 : ℝ} (hab : 4 < b - a)
    (S : ι → Finset ℂ) (ell : ι → ℝ) (hell : ∀ i, 0 ≤ ell i)
    {F : ℝ → ℝ} (hF : C2Bound a b F M0 M1 M2)
    {A : ℕ → Finset ι} {W : ℕ → ι → ℝ} {bseq : ℕ → ℝ}
    (hw : ∀ n, ∀ i ∈ A n, 0 ≤ W n i)
    (hb_lim : Tendsto bseq atTop (𝓝 (valK a b S ell F)))
    (hd : ∀ n, ∀ x ∈ Set.Icc a b, (∀ i ∈ A n, (x : ℂ) ∉ S i) →
      bseq n + ∑ i ∈ A n, W n i * RootSplit.Circle.potential S ell i (x : ℂ) ≤ F x)
    {μ : Measure ℝ} (hK : FeasibleK a b S ell μ)
    (hmin : (∫ x, F x ∂μ) = valK a b S ell F) :
    RootSplit.Circle.Target S ell A W (emb μ) := by
  have := hK.1.1
  have := hK.2.1
  have hfirst : Integrable (fun z : ℂ => ‖z‖) (emb μ) := by
    rw [emb, integrable_map_measure continuous_norm.aestronglyMeasurable
      Complex.measurable_ofReal.aemeasurable]
    refine (integrable_const (max |a| |b|)).mono'
      (continuous_norm.comp Complex.continuous_ofReal).aestronglyMeasurable ?_
    filter_upwards [hK.1.2.1] with x hx
    rw [Function.comp_apply, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _),
      Complex.norm_real, Real.norm_eq_abs, abs_le]
    exact ⟨by linarith [neg_abs_le a, le_max_left |a| |b|, hx.1],
      hx.2.trans ((le_abs_self b).trans (le_max_right |a| |b|))⟩
  have hgood : LogKernel.good (emb μ) (emb μ) := emb_good hK.2.2.1
  have hE : 0 ≤ LogKernel.energy (emb μ) (emb μ) := by
    rw [emb_energy μ]; exact hK.2.2.2
  have hpot_int : ∀ i, Integrable (RootSplit.Circle.potential S ell i) (emb μ) := by
    intro i
    have hm : Measurable (RootSplit.Circle.potential S ell i) := by
      unfold RootSplit.Circle.potential; fun_prop
    rw [emb, integrable_map_measure hm.aestronglyMeasurable Complex.measurable_ofReal.aemeasurable]
    exact (hK.1.2.2 i).2.1
  have hpot_nn : ∀ i, 0 ≤ ∫ z, RootSplit.Circle.potential S ell i z ∂emb μ := by
    intro i
    have hm : Measurable (RootSplit.Circle.potential S ell i) := by
      unfold RootSplit.Circle.potential; fun_prop
    rw [emb, integral_map Complex.measurable_ofReal.aemeasurable hm.aestronglyMeasurable]
    exact (hK.1.2.2 i).2.2
  let Fc : ℂ → ℝ := fun z => F (clamp a b z.re)
  have hFc_cont : Continuous Fc :=
    (continuous_comp_clamp (by linarith) hF.continuousOn).comp Complex.continuous_re
  have hFc_int : Integrable Fc (emb μ) := by
    rw [emb, integrable_map_measure hFc_cont.measurable.aestronglyMeasurable
      Complex.measurable_ofReal.aemeasurable]
    have h1 := integrable_of_continuousOn hK.1.2.1 hF.continuousOn
    exact h1.congr (hK.1.2.1.mono fun x hx => by simp only [Function.comp_apply, Fc, Complex.ofReal_re, clamp_eq_self hx])
  have hFc_eq : (∫ z, Fc z ∂emb μ) = valK a b S ell F := by
    rw [← hmin, emb, integral_map Complex.measurable_ofReal.aemeasurable hFc_cont.measurable.aestronglyMeasurable]
    exact integral_congr_ae (hK.1.2.1.mono fun x hx => by simp only [Fc, Complex.ofReal_re, clamp_eq_self hx])
  obtain ⟨bmin, hbmin⟩ := hb_lim.bddBelow_range
  let L : ℝ := regConst a b M0 M1 M2 bmin
  refine Target.of_pointwise hfirst hgood hE hpot_int hpot_nn hw hFc_int (hFc_eq ▸ hb_lim) (L := L) ?_
  intro n v hv0 hv1
  have hv_sqrt : v ≤ 1 / Real.sqrt 2 := by
    have hsq : Real.sqrt 2 ≤ 2 := by
      rw [Real.sqrt_le_left (by norm_num)]; norm_num
    calc v ≤ 1 / 2 := hv1
      _ ≤ 1 / Real.sqrt 2 := one_div_le_one_div_of_le (Real.sqrt_pos.mpr (by norm_num)) hsq
  have hae_Icc : ∀ᵐ z : ℂ ∂emb μ, z ∈ Complex.ofReal '' Set.Icc a b := by
    have himg_eq : Complex.ofReal '' Set.Icc a b =
        (Complex.im ⁻¹' {0}) ∩ (Complex.re ⁻¹' Set.Icc a b) := by
      ext z; constructor
      · rintro ⟨x, hx, rfl⟩; exact ⟨by simp, by simpa using hx⟩
      · rintro ⟨him, hre⟩; exact ⟨z.re, hre, Complex.ext rfl (by simpa using him.symm)⟩
    have hmeas_img : MeasurableSet (Complex.ofReal '' Set.Icc a b) := by
      rw [himg_eq]
      exact ((measurableSet_singleton (0 : ℝ)).preimage Complex.measurable_im).inter
        (measurableSet_Icc.preimage Complex.measurable_re)
    exact (ae_map_iff Complex.measurable_ofReal.aemeasurable hmeas_img).mpr
      (hK.1.2.1.mono fun x hx => ⟨x, hx, rfl⟩)
  filter_upwards [hae_Icc] with z hz
  obtain ⟨x, hx, rfl⟩ := hz
  have hreg := regularized_minorant hab S ell hell hF (hw n) (hd n) hv0 hv_sqrt hx
  have hbn : bmin ≤ bseq n := hbmin ⟨n, rfl⟩
  have hL_le : regConst a b M0 M1 M2 (bseq n) ≤ L := by
    unfold L regConst
    have hc : 0 ≤ max 1 (arcConst a b) := zero_le_one.trans (le_max_left _ _)
    gcongr
  have hvv : regConst a b M0 M1 M2 (bseq n) * v ≤ L * v :=
    mul_le_mul_of_nonneg_right hL_le hv0.le
  change bseq n + ∑ i ∈ A n, W n i * cut S ell (v ^ 2) i (x : ℂ) ≤ Fc (x : ℂ) + L * v
  have hFcx : Fc (x : ℂ) = F x := by simp only [Fc, Complex.ofReal_re, clamp_eq_self hx]
  rw [hFcx]
  linarith

/-- Unconditional Theorem 2 on `[a, b]`: when `valP = valK`, every dual sequence
with `b_n → valK` and arbitrary sublist selection `a_n` admits a common subsequence
whose root measures converge to `∑ β_i δ_{S i} + m • emb μ` for EVERY minimizer `μ ∈ FeasibleK`. -/
theorem theorem_2 {a b M0 M1 M2 : ℝ} (hab : 4 < b - a)
    {S : ι → Finset ℂ} {ell : ι → ℝ} (G : RootSplit.Circle.Config S ell)
    {F : ℝ → ℝ} (hF : C2Bound a b F M0 M1 M2)
    (A : ℕ → Finset ι) (W a_sub : ℕ → ι → ℝ) (bseq : ℕ → ℝ)
    (hw : ∀ n, ∀ i ∈ A n, 0 ≤ W n i)
    (ha : ∀ n i, a_sub n i ≠ 0 → i ∈ A n ∧ a_sub n i = W n i)
    (hb_lim : Tendsto bseq atTop (𝓝 (valK a b S ell F)))
    (hd : ∀ n, ∀ x ∈ Set.Icc a b, (∀ i ∈ A n, (x : ℂ) ∉ S i) →
      bseq n + ∑ i ∈ A n, W n i * RootSplit.Circle.potential S ell i (x : ℂ) ≤ F x) :
    ∃ (C : ℝ) (φ : ℕ → ℕ) (β : ι → ℝ) (ρ : FiniteMeasure ℂ)
      (B : RootSplit.Budget (a_sub ∘ φ) β (RootSplit.degree (RootSplit.Circle.centers S))
        (RootSplit.Circle.complexity S ell) C),
      StrictMono φ ∧ Tendsto B.whole atTop (𝓝 ρ) ∧
      (∀ i, Tendsto (fun n => a_sub (φ n) i) atTop (𝓝 (β i))) ∧
      0 ≤ B.residualMass ρ ∧
      (∀ (μ : Measure ℝ), FeasibleK a b S ell μ → (∫ x, F x ∂μ) = valK a b S ell F →
        (ρ : Measure ℂ) = (Measure.sum fun i => ENNReal.ofReal (β i) •
          ∑ z ∈ S i, Measure.dirac z) + ENNReal.ofReal (B.residualMass ρ) • emb μ ∧
        B.residualMass ρ * TraceEmbedding.energy μ = 0 ∧
        ∀ i, 0 < β i → (∫ x : ℝ, RootSplit.Circle.potential S ell i (x : ℂ) ∂μ) = 0) ∧
      (0 < B.residualMass ρ →
        ∀ μ ν : Measure ℝ, FeasibleK a b S ell μ → FeasibleK a b S ell ν →
          (∫ x, F x ∂μ) = valK a b S ell F → (∫ x, F x ∂ν) = valK a b S ell F →
          μ = ν) := by
  obtain ⟨bmin, hbmin⟩ := hb_lim.bddBelow_range
  let C : ℝ := max 1 (arcConst a b) * max 0 (M0 - bmin)
  have hbudget : ∀ n, ∑ i ∈ A n, W n i * RootSplit.Circle.complexity S ell i ≤ C := by
    intro n
    have h1 := complexity_budget hab S ell G.nn (M := M0)
      (fun x hx => (abs_le.mp (hF.bound0 x hx)).2) (hw n) (hd n)
    have hbn : bmin ≤ bseq n := hbmin ⟨n, rfl⟩
    have hc : 0 ≤ max 1 (arcConst a b) := zero_le_one.trans (le_max_left _ _)
    exact h1.trans (mul_le_mul_of_nonneg_left ((sub_le_sub_left hbn M0).trans (le_max_right 0 _)) hc)
  obtain ⟨φ, β, ρ, B, hφ, hρ, hpt, hres_nn, hid, huniq⟩ := G.limits hw hbudget ha
  refine ⟨C, φ, β, ρ, B, hφ, hρ, hpt, hres_nn, ?_, ?_⟩
  · intro μ hK hmin
    have := hK.1.1
    have := hK.2.1
    have hT := emb_target_of_minimizer hab S ell G.nn hF hw hb_lim hd hK hmin
    obtain ⟨hdecomp, hE0, hsat⟩ := hid (emb μ) hT
    refine ⟨hdecomp, ?_, ?_⟩
    · rwa [emb_energy μ] at hE0
    · intro i hβi
      have h1 := hsat i hβi
      have hm : Measurable (RootSplit.Circle.potential S ell i) := by
        unfold RootSplit.Circle.potential; fun_prop
      rwa [emb, integral_map Complex.measurable_ofReal.aemeasurable hm.aestronglyMeasurable] at h1
  · intro hpos μ ν hKμ hKν hminμ hminν
    have := hKμ.1.1; have := hKμ.2.1
    have := hKν.1.1; have := hKν.2.1
    have heq := huniq hpos (emb μ) (emb ν)
      (emb_target_of_minimizer hab S ell G.nn hF hw hb_lim hd hKμ hminμ)
      (emb_target_of_minimizer hab S ell G.nn hF hw hb_lim hd hKν hminν)
    ext s hs
    have himg_eq : Complex.ofReal '' s = (Complex.im ⁻¹' {0}) ∩ (Complex.re ⁻¹' s) := by
      ext z; constructor
      · rintro ⟨x, hx, rfl⟩; exact ⟨by simp, by simpa using hx⟩
      · rintro ⟨him, hre⟩; exact ⟨z.re, hre, Complex.ext rfl (by simpa using him.symm)⟩
    have himg : MeasurableSet (Complex.ofReal '' s) := by
      rw [himg_eq]
      exact ((measurableSet_singleton (0 : ℝ)).preimage Complex.measurable_im).inter
        (hs.preimage Complex.measurable_re)
    have h1 := congrArg (fun m : Measure ℂ => m (Complex.ofReal '' s)) heq
    rw [emb, emb, Measure.map_apply Complex.measurable_ofReal himg,
      Measure.map_apply Complex.measurable_ofReal himg,
      Set.preimage_image_eq s Complex.ofReal_injective] at h1
    exact h1

#print axioms smooth_potential_lower
#print axioms smooth_field_bound
#print axioms regularized_minorant
#print axioms linear_rate_of_gap
#print axioms theorem_2

end NeonSmooth
end

