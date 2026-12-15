import RootSplitGeneral
import ChebEveryHeight
import SmithEnergyGlobal
import TraceArcsineFour
import TraceEmbedding
import TraceRepulsionKernel

/-!
Rescaled arcsine measures and the finite complexity bound.
- Rescaled arcsine measure `arcsine a b` on a closed interval `[a, b]` of length `> 4`
- Feasible classes `FeasibleP` and `FeasibleK`
- Feasibility of `arcsine a b ∈ FeasibleK` (`arcsine_mem_K`)
- Uniform complexity budget for finite dual minorants (`complexity_budget`)
-/

noncomputable section
open MeasureTheory Filter Finset Real Set TraceEmbedding TraceArcsine TraceArcsineFour
open RootSplit.Circle LogKernel
open scoped Topology Classical ENNReal NNReal

namespace NeonInterval

variable {ι : Type*}

/-! ### Rescaled arcsine measure on [a, b] -/

def scale (a b : ℝ) : ℝ := (b - a) / 4

def affineMap (a b : ℝ) (t : ℝ) : ℝ := a + scale a b * t

def arcsine (a b : ℝ) : Measure ℝ := TraceArcsineFour.law.map (affineMap a b)

lemma scale_pos {a b : ℝ} (hab : 4 < b - a) : 0 < scale a b := by
  unfold scale; linarith

lemma one_lt_scale {a b : ℝ} (hab : 4 < b - a) : 1 < scale a b := by
  unfold scale; linarith

lemma log_scale_pos {a b : ℝ} (hab : 4 < b - a) : 0 < log (scale a b) :=
  Real.log_pos (one_lt_scale hab)

lemma affineMap_cont (a b : ℝ) : Continuous (affineMap a b) := by
  unfold affineMap; fun_prop

lemma affineMap_inj {a b : ℝ} (hab : 4 < b - a) : Function.Injective (affineMap a b) := by
  intro x y h
  unfold affineMap at h
  have hs : 0 < scale a b := scale_pos hab
  nlinarith

instance arcsine_prob (a b : ℝ) : IsProbabilityMeasure (arcsine a b) :=
  Measure.isProbabilityMeasure_map (affineMap_cont a b).measurable.aemeasurable

lemma arcsine_diffuse {a b : ℝ} (hab : 4 < b - a) : NullSingletonClass (arcsine a b) := by
  constructor
  intro x
  rw [arcsine, Measure.map_apply (affineMap_cont a b).measurable (measurableSet_singleton x)]
  exact ((Set.finite_singleton x).preimage (affineMap_inj hab).injOn).measure_zero _

lemma law_mem_Icc : ∀ᵐ t ∂TraceArcsineFour.law, t ∈ Set.Icc (0 : ℝ) 4 := by
  apply (ae_map_iff TraceArcsineFour.cont.measurable.aemeasurable measurableSet_Icc).mpr
  filter_upwards [TraceArcsineFour.on_sphere] with u hu
  have hn : ‖u‖ = 1 := by simpa [mem_sphere_iff_norm] using hu
  have h := abs_le.mp ((Complex.abs_re_le_norm u).trans hn.le)
  constructor <;> unfold TraceArcsineFour.point <;> linarith

lemma arcsine_support {a b : ℝ} (hab : 4 < b - a) :
    ∀ᵐ x ∂arcsine a b, x ∈ Set.Icc a b := by
  apply (ae_map_iff (affineMap_cont a b).measurable.aemeasurable measurableSet_Icc).mpr
  filter_upwards [law_mem_Icc] with t ht
  have hs := scale_pos hab
  unfold affineMap scale
  constructor <;> nlinarith [ht.1, ht.2]

lemma affine_log_sub {a b : ℝ} (hab : 4 < b - a) (z : ℂ) (t : ℝ)
    (ht : (t : ℂ) ≠ (z - a) / (scale a b : ℂ)) :
    log ‖((affineMap a b t : ℝ) : ℂ) - z‖ =
      log (scale a b) + log ‖(t : ℂ) - (z - a) / (scale a b : ℂ)‖ := by
  have hs := scale_pos hab
  have hsc : (scale a b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
  have he : ((affineMap a b t : ℝ) : ℂ) - z =
      (scale a b : ℂ) * ((t : ℂ) - (z - a) / (scale a b : ℂ)) := by
    unfold affineMap
    push_cast
    field_simp
    ring
  rw [he, norm_mul, log_mul (norm_ne_zero_iff.mpr hsc)
    (norm_ne_zero_iff.mpr (sub_ne_zero.mpr ht)),
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs]

lemma law_linear_eval (w : ℂ) :
    (∫ t : ℝ, log ‖(t : ℂ) - w‖ ∂TraceArcsineFour.law) =
      log⁺ ‖first (2 * w)‖ + log⁺ ‖second (2 * w)‖ := by
  let f := fun x : ℝ => log ‖(x : ℂ) - w‖
  have hm : Measurable f := by unfold f; fun_prop
  have hg : Measurable (G (2 * w)) := by unfold G; fun_prop
  have hi := TraceCircleMeasure.int_circle hg (avg_G (2 * w)).1
  have he : f ∘ TraceArcsineFour.point =ᵐ[TraceCircleMeasure.ω 0 1]
      (fun u => G (2 * w) u - log 2) :=
    (TraceArcsineFour.ae_kernel w).mono fun _ hu => hu.2
  change (∫ t, f t ∂TraceArcsineFour.law) = _
  rw [TraceArcsineFour.law, integral_map TraceArcsineFour.cont.measurable.aemeasurable
    hm.aestronglyMeasurable]
  change (∫ u, (f ∘ TraceArcsineFour.point) u ∂TraceCircleMeasure.ω 0 1) = _
  rw [integral_congr_ae he, integral_sub hi (integrable_const _), integral_const,
    probReal_univ, one_smul, TraceCircleMeasure.avg_circle _ _ hg, (avg_G (2 * w)).2]
  unfold TraceArcsine.J
  ring

lemma arcsine_linear {a b : ℝ} (hab : 4 < b - a) (z : ℂ) :
    Integrable (fun x : ℝ => log ‖(x : ℂ) - z‖) (arcsine a b) ∧
    (∫ x : ℝ, log ‖(x : ℂ) - z‖ ∂arcsine a b) =
      log (scale a b) +
      log⁺ ‖first (2 * ((z - a) / (scale a b : ℂ)))‖ +
      log⁺ ‖second (2 * ((z - a) / (scale a b : ℂ)))‖ := by
  let w : ℂ := (z - a) / (scale a b : ℂ)
  have hm : Measurable (fun x : ℝ => log ‖(x : ℂ) - z‖) := by fun_prop
  have hae : ∀ᵐ t : ℝ ∂TraceArcsineFour.law, (t : ℂ) ≠ w := by
    rw [ae_iff]
    have hpre : {t : ℝ | ¬ (t : ℂ) ≠ w} = Complex.ofReal ⁻¹' {w} := by
      ext t; simp
    rw [hpre]
    exact ((Set.finite_singleton w).preimage Complex.ofReal_injective.injOn).measure_zero _
  have he : (fun t : ℝ => log ‖((affineMap a b t : ℝ) : ℂ) - z‖) =ᵐ[TraceArcsineFour.law]
      (fun t : ℝ => log (scale a b) + log ‖(t : ℂ) - w‖) :=
    hae.mono fun t ht => affine_log_sub hab z t ht
  have hi : Integrable (fun t : ℝ => log (scale a b) + log ‖(t : ℂ) - w‖) TraceArcsineFour.law :=
    (integrable_const _).add (TraceArcsineFour.linear_test w).1
  rw [arcsine, integrable_map_measure hm.aestronglyMeasurable
    (affineMap_cont a b).measurable.aemeasurable,
    integral_map (affineMap_cont a b).measurable.aemeasurable hm.aestronglyMeasurable]
  refine ⟨hi.congr he.symm, ?_⟩
  change (∫ t, log ‖((affineMap a b t : ℝ) : ℂ) - z‖ ∂TraceArcsineFour.law) = _
  rw [integral_congr_ae he, integral_add (integrable_const _) (TraceArcsineFour.linear_test w).1,
    integral_const, probReal_univ, one_smul, law_linear_eval w, add_assoc]

lemma arcsine_linear_lower {a b : ℝ} (hab : 4 < b - a) (z : ℂ) :
    log (scale a b) ≤ ∫ x : ℝ, log ‖(x : ℂ) - z‖ ∂arcsine a b := by
  rw [(arcsine_linear hab z).2]
  linarith [posLog_nonneg (x := ‖first (2 * ((z - a) / (scale a b : ℂ)))‖),
    posLog_nonneg (x := ‖second (2 * ((z - a) / (scale a b : ℂ)))‖)]

def arcConst (a b : ℝ) : ℝ :=
  (1 + log (max 1 (|a| + 4 * scale a b))) / min 1 (log (scale a b))

lemma arcConst_pos {a b : ℝ} (hab : 4 < b - a) : 0 < arcConst a b := by
  unfold arcConst
  have h1 : 0 < min 1 (log (scale a b)) := lt_min zero_lt_one (log_scale_pos hab)
  have h2 : 0 ≤ log (max 1 (|a| + 4 * scale a b)) := log_nonneg (le_max_left _ _)
  positivity

lemma arcsine_log_lower {a b : ℝ} (hab : 4 < b - a) (z : ℂ) :
    1 + log⁺ ‖z‖ ≤ arcConst a b * ∫ x : ℝ, log ‖(x : ℂ) - z‖ ∂arcsine a b := by
  let r := scale a b
  have hr : 0 < r := scale_pos hab
  let w : ℂ := 2 * ((z - a) / (r : ℂ))
  let u := max 1 ‖first w‖
  let v := max 1 ‖second w‖
  have hu : 1 ≤ u := le_max_left _ _
  have hv : 1 ≤ v := le_max_left _ _
  have huv : 1 ≤ u * v := one_le_mul_of_one_le_of_one_le hu hv
  have h1 : ‖first w‖ ≤ u * v := (le_max_right _ _).trans (le_mul_of_one_le_right (by positivity) hv)
  have h2 : ‖second w‖ ≤ u * v := (le_max_right _ _).trans (le_mul_of_one_le_left (by positivity) hu)
  have hw_eq : w = 4 + 2 * (first w + second w) := by
    unfold TraceArcsine.first TraceArcsine.second; ring
  have hrc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have hz_eq : z = (a : ℂ) + (r : ℂ) * (2 + (first w + second w)) := by
    have hzw : (r : ℂ) * w = 2 * (z - a) := by
      unfold w; field_simp
    have hzw2 : (r : ℂ) * (4 + 2 * (first w + second w)) = 2 * (z - a) := by
      rw [← hw_eq]; exact hzw
    linear_combination -hzw2 / 2
  have hzn : ‖z‖ ≤ (|a| + 4 * r) * (u * v) := by
    calc ‖z‖ = ‖(a : ℂ) + (r : ℂ) * (2 + (first w + second w))‖ := by rw [hz_eq]
      _ ≤ ‖(a : ℂ)‖ + ‖(r : ℂ) * (2 + (first w + second w))‖ := norm_add_le _ _
      _ = |a| + r * ‖(2 : ℂ) + (first w + second w)‖ := by
            rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_real,
              Real.norm_eq_abs, abs_of_pos hr]
      _ ≤ |a| + r * (2 + (‖first w‖ + ‖second w‖)) := by
            gcongr
            exact (norm_add_le _ _).trans (by
              rw [show ‖(2 : ℂ)‖ = 2 by norm_num]
              gcongr
              exact norm_add_le _ _)
      _ ≤ |a| * (u * v) + r * (2 * (u * v) + (u * v + u * v)) := by
            have ha1 : |a| ≤ |a| * (u * v) := le_mul_of_one_le_right (abs_nonneg a) huv
            have h2uv : (2 : ℝ) ≤ 2 * (u * v) := by linarith
            nlinarith
      _ = (|a| + 4 * r) * (u * v) := by ring
  let M := max 1 (|a| + 4 * r)
  have hM : 1 ≤ M := le_max_left _ _
  have hmaxz : max 1 ‖z‖ ≤ M * (u * v) := by
    refine max_le (one_le_mul_of_one_le_of_one_le hM huv) ?_
    exact hzn.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
  have hlogz : log⁺ ‖z‖ ≤ log M + log⁺ ‖first w‖ + log⁺ ‖second w‖ := by
    rw [posLog_eq_log_max_one (norm_nonneg z), posLog_eq_log_max_one (norm_nonneg _),
      posLog_eq_log_max_one (norm_nonneg _)]
    have hle := Real.log_le_log (by positivity) hmaxz
    rw [Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity)] at hle
    linarith
  have hpot := (arcsine_linear hab z).2
  change (∫ x : ℝ, log ‖(x : ℂ) - z‖ ∂arcsine a b) =
    log r + log⁺ ‖first w‖ + log⁺ ‖second w‖ at hpot
  rw [hpot]
  let m := min 1 (log r)
  have hm : 0 < m := lt_min zero_lt_one (log_scale_pos hab)
  have hMlog : 0 ≤ log M := log_nonneg hM
  have h1m : m ≤ 1 := min_le_left _ _
  have hrm : m ≤ log r := min_le_right _ _
  have hfl : 0 ≤ log⁺ ‖first w‖ := posLog_nonneg
  have hsl : 0 ≤ log⁺ ‖second w‖ := posLog_nonneg
  change 1 + log⁺ ‖z‖ ≤ ((1 + log M) / m) * (log r + log⁺ ‖first w‖ + log⁺ ‖second w‖)
  rw [div_mul_eq_mul_div, le_div_iff₀ hm]
  nlinarith

lemma arcsine_finiteLog_and_energy {a b : ℝ} (hab : 4 < b - a) :
    TraceGood.finiteLog (arcsine a b) ∧
    TraceEmbedding.energy (arcsine a b) = log (scale a b) := by
  have hs := scale_pos hab
  have hlaw_fl : TraceGood.finiteLog TraceArcsineFour.law :=
    (SmithEnergy.Global.energy_bound TraceArcsineFour.admissible).2.1
  have hlaw_en : TraceEmbedding.energy TraceArcsineFour.law = 0 :=
    ChebEnergy.Interval.law_energy
  have hg : Measurable (fun u : ℝ × ℝ => log |u.1 - u.2|) := by fun_prop
  have hf : Measurable (affineMap a b) := (affineMap_cont a b).measurable
  have hae : (fun u : ℝ × ℝ => log |affineMap a b u.1 - affineMap a b u.2|) =ᵐ[
      TraceArcsineFour.law.prod TraceArcsineFour.law]
      (fun u : ℝ × ℝ => log (scale a b) + log |u.1 - u.2|) := by
    filter_upwards [TraceRepulsion.ae_distinct (μ := TraceArcsineFour.law)] with u hu
    have hdiff : affineMap a b u.1 - affineMap a b u.2 = scale a b * (u.1 - u.2) := by
      unfold affineMap; ring
    rw [hdiff, abs_mul, abs_of_pos hs, log_mul hs.ne' (abs_ne_zero.mpr (sub_ne_zero.mpr hu))]
  have hi : Integrable (fun u : ℝ × ℝ => log (scale a b) + log |u.1 - u.2|)
      (TraceArcsineFour.law.prod TraceArcsineFour.law) :=
    (integrable_const _).add hlaw_fl
  unfold TraceGood.finiteLog TraceEmbedding.energy arcsine
  rw [Measure.map_prod_map _ _ hf hf,
    integrable_map_measure hg.aestronglyMeasurable (hf.prodMap hf).aemeasurable,
    integral_map (hf.prodMap hf).aemeasurable hg.aestronglyMeasurable]
  refine ⟨hi.congr hae.symm, ?_⟩
  change (∫ u : ℝ × ℝ, log |affineMap a b u.1 - affineMap a b u.2|
    ∂TraceArcsineFour.law.prod TraceArcsineFour.law) = _
  rw [integral_congr_ae hae, integral_add (integrable_const _) hlaw_fl, integral_const,
    probReal_univ, one_smul]
  unfold TraceEmbedding.energy at hlaw_en
  linarith

/-! ### Feasible sets P and K on [a, b] -/

def FeasibleP (a b : ℝ) (S : ι → Finset ℂ) (ell : ι → ℝ) (μ : Measure ℝ) : Prop :=
  IsProbabilityMeasure μ ∧
  (∀ᵐ x ∂μ, x ∈ Set.Icc a b) ∧
  ∀ i : ι,
    (∀ᵐ (x : ℝ) ∂μ, (x : ℂ) ∉ S i) ∧
    Integrable (fun x : ℝ => potential S ell i (x : ℂ)) μ ∧
    0 ≤ ∫ x : ℝ, potential S ell i (x : ℂ) ∂μ

def FeasibleK (a b : ℝ) (S : ι → Finset ℂ) (ell : ι → ℝ) (μ : Measure ℝ) : Prop :=
  FeasibleP a b S ell μ ∧
  NullSingletonClass μ ∧
  TraceGood.finiteLog μ ∧
  0 ≤ TraceEmbedding.energy μ

lemma arcsine_potential {a b : ℝ} (hab : 4 < b - a) (S : ι → Finset ℂ) (ell : ι → ℝ)
    (hell : ∀ i, 0 ≤ ell i) (i : ι) :
    (∀ᵐ (x : ℝ) ∂arcsine a b, (x : ℂ) ∉ S i) ∧
    Integrable (fun x : ℝ => potential S ell i (x : ℂ)) (arcsine a b) ∧
    complexity S ell i ≤
      max 1 (arcConst a b) * ∫ x : ℝ, potential S ell i (x : ℂ) ∂arcsine a b := by
  have := arcsine_diffuse hab
  have hzero : ∀ᵐ (x : ℝ) ∂arcsine a b, (x : ℂ) ∉ S i := by
    rw [ae_iff]
    have hpre : {x : ℝ | ¬ (x : ℂ) ∉ S i} = Complex.ofReal ⁻¹' (S i : Set ℂ) := by
      ext x; simp
    rw [hpre]
    exact ((S i).finite_toSet.preimage Complex.ofReal_injective.injOn).measure_zero _
  have hint : Integrable (fun x : ℝ => potential S ell i (x : ℂ)) (arcsine a b) := by
    unfold RootSplit.Circle.potential
    exact (integrable_const _).add (integrable_finsetSum _ fun z _ => (arcsine_linear hab z).1)
  refine ⟨hzero, hint, ?_⟩
  unfold RootSplit.Circle.potential
  rw [integral_add (integrable_const _) (integrable_finsetSum _ fun z _ => (arcsine_linear hab z).1),
    integral_const, probReal_univ, one_smul,
    integral_finsetSum _ fun z _ => (arcsine_linear hab z).1]
  let C := max 1 (arcConst a b)
  have hC1 : 1 ≤ C := le_max_left _ _
  have hCa : arcConst a b ≤ C := le_max_right _ _
  have hsum : ∑ z ∈ S i, (1 + log⁺ ‖z‖) ≤
      C * ∑ z ∈ S i, ∫ x : ℝ, log ‖(x : ℂ) - z‖ ∂arcsine a b := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun z _ => ?_
    have hnn : 0 ≤ ∫ x : ℝ, log ‖(x : ℂ) - z‖ ∂arcsine a b :=
      (log_scale_pos hab).le.trans (arcsine_linear_lower hab z)
    exact (arcsine_log_lower hab z).trans (mul_le_mul_of_nonneg_right hCa hnn)
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one] at hsum
  unfold complexity
  have hell_le : ell i ≤ C * ell i := le_mul_of_one_le_left (hell i) hC1
  linarith

theorem arcsine_mem_K {a b : ℝ} (hab : 4 < b - a) (S : ι → Finset ℂ) (ell : ι → ℝ)
    (hell : ∀ i, 0 ≤ ell i) :
    FeasibleK a b S ell (arcsine a b) := by
  have hfl := arcsine_finiteLog_and_energy hab
  refine ⟨⟨inferInstance, arcsine_support hab, fun i => ?_⟩,
    arcsine_diffuse hab, hfl.1, hfl.2 ▸ (log_scale_pos hab).le⟩
  obtain ⟨hz, hi, hc⟩ := arcsine_potential hab S ell hell i
  refine ⟨hz, hi, ?_⟩
  have hC : 0 < max 1 (arcConst a b) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hcomp : 0 ≤ complexity S ell i := by
    unfold complexity
    have h1 : 0 ≤ ((S i).card : ℝ) := Nat.cast_nonneg _
    have h2 : 0 ≤ ell i := hell i
    have h3 : 0 ≤ ∑ z ∈ S i, log⁺ ‖z‖ := Finset.sum_nonneg fun _ _ => posLog_nonneg
    linarith
  nlinarith

/-- Uniform complexity bound for any finite dual minorant on [a, b]. -/
theorem complexity_budget {a b : ℝ} (hab : 4 < b - a) (S : ι → Finset ℂ) (ell : ι → ℝ)
    (hell : ∀ i, 0 ≤ ell i) {F : ℝ → ℝ} {M : ℝ} (hF : ∀ x ∈ Set.Icc a b, F x ≤ M)
    {A : Finset ι} {w : ι → ℝ} (hw : ∀ i ∈ A, 0 ≤ w i) {b₀ : ℝ}
    (hd : ∀ x ∈ Set.Icc a b, (∀ i ∈ A, (x : ℂ) ∉ S i) →
      b₀ + ∑ i ∈ A, w i * potential S ell i (x : ℂ) ≤ F x) :
    ∑ i ∈ A, w i * complexity S ell i ≤ max 1 (arcConst a b) * (M - b₀) := by
  have hC : 0 ≤ max 1 (arcConst a b) := zero_le_one.trans (le_max_left _ _)
  have hae_roots : ∀ᵐ (x : ℝ) ∂arcsine a b, ∀ i ∈ A, (x : ℂ) ∉ S i :=
    (eventually_all_finset A).mpr fun i _ => (arcsine_potential hab S ell hell i).1
  have hae : ∀ᵐ (x : ℝ) ∂arcsine a b,
      b₀ + ∑ i ∈ A, w i * potential S ell i (x : ℂ) ≤ M := by
    filter_upwards [arcsine_support hab, hae_roots] with x hx hr
    exact (hd x hx hr).trans (hF x hx)
  have hint_sum : Integrable (fun x : ℝ => ∑ i ∈ A, w i * potential S ell i (x : ℂ))
      (arcsine a b) :=
    integrable_finsetSum A fun i _ => (arcsine_potential hab S ell hell i).2.1.const_mul (w i)
  have hint_lhs : Integrable (fun x : ℝ => b₀ + ∑ i ∈ A, w i * potential S ell i (x : ℂ))
      (arcsine a b) := (integrable_const _).add hint_sum
  have hmono := integral_mono_ae hint_lhs (integrable_const M) hae
  rw [integral_add (integrable_const _) hint_sum, integral_const, integral_const,
    probReal_univ, one_smul, one_smul, integral_finsetSum A fun i _ =>
      (arcsine_potential hab S ell hell i).2.1.const_mul (w i)] at hmono
  simp_rw [integral_const_mul] at hmono
  have hstep : ∑ i ∈ A, w i * complexity S ell i ≤
      max 1 (arcConst a b) * ∑ i ∈ A, w i * ∫ x : ℝ, potential S ell i (x : ℂ) ∂arcsine a b := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi => ?_
    have hc := (arcsine_potential hab S ell hell i).2.2
    have hmul := mul_le_mul_of_nonneg_left hc (hw i hi)
    linarith
  exact hstep.trans (mul_le_mul_of_nonneg_left (by linarith) hC)

#print axioms arcsine_mem_K
#print axioms complexity_budget
end NeonInterval
end


