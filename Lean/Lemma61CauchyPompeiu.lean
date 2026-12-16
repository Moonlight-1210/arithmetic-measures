import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.Tactic
import HolomorphicObstruction

/-!
# Lemma 6.1: Planar `χ_h` Smoothing, Rectangular Cauchy–Pompeiu Formula, and `hcauchy` Elimination
-/

namespace Lemma61CauchyPompeiu

open Real Complex MeasureTheory Filter Set
open scoped ENNReal Topology

/-! ### Part 1: AM-GM planar `1 / ‖z - w‖` bound and `χ_h` `L¹` convergence -/

/-- AM-GM bound on `ℝ²`: for `x ≠ 0` and `y ≠ 0`,
`1 / √(x² + y²) ≤ (1 / √2) * |x|⁻¹/² * |y|⁻¹/²`. -/
lemma amgm_inv_norm_le (x y : ℝ) (hx : x ≠ 0) (hy : y ≠ 0) :
    (Real.sqrt (x ^ 2 + y ^ 2))⁻¹ ≤
      (Real.sqrt 2)⁻¹ * (Real.sqrt |x|)⁻¹ * (Real.sqrt |y|)⁻¹ := by
  have hxpos : 0 < |x| := abs_pos.mpr hx
  have hypos : 0 < |y| := abs_pos.mpr hy
  have hamgm : 2 * |x| * |y| ≤ x ^ 2 + y ^ 2 := by
    have hsq : 0 ≤ (|x| - |y|) ^ 2 := sq_nonneg _
    nlinarith [sq_abs x, sq_abs y]
  have hsqrt_le : Real.sqrt (2 * |x| * |y|) ≤ Real.sqrt (x ^ 2 + y ^ 2) :=
    Real.sqrt_le_sqrt hamgm
  have hsqrt_prod : Real.sqrt (2 * |x| * |y|) = Real.sqrt 2 * Real.sqrt |x| * Real.sqrt |y| := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num)]
  rw [hsqrt_prod] at hsqrt_le
  have hpos : 0 < Real.sqrt 2 * Real.sqrt |x| * Real.sqrt |y| := by positivity
  calc (Real.sqrt (x ^ 2 + y ^ 2))⁻¹
      ≤ (Real.sqrt 2 * Real.sqrt |x| * Real.sqrt |y|)⁻¹ := inv_anti₀ hpos hsqrt_le
    _ = (Real.sqrt 2)⁻¹ * (Real.sqrt |x|)⁻¹ * (Real.sqrt |y|)⁻¹ := by
        rw [mul_inv, mul_inv]

/-- 1D improper integral `∫⁻ t in [-h, h], ofReal (√|t|)⁻¹ ≤ ofReal (4 √h)` via FTC of `2 √t`. -/
lemma lintegral_inv_sqrt_abs_Icc (h : ℝ) (hh : 0 < h) :
    ∫⁻ t in Set.Icc (-h) h, ENNReal.ofReal (Real.sqrt |t|)⁻¹ ≤ ENNReal.ofReal (4 * Real.sqrt h) := by
  have hpos_int : ∫⁻ t in Set.Ioo (0 : ℝ) h, ENNReal.ofReal (Real.sqrt t)⁻¹ ≤
      ENNReal.ofReal (2 * Real.sqrt h) := by
    have hstep : ∀ n : ℕ,
        ∫⁻ t in Set.Icc (h / ((n : ℝ) + 2)) h, ENNReal.ofReal (Real.sqrt t)⁻¹ ≤
          ENNReal.ofReal (2 * Real.sqrt h) := by
      intro n
      set a := h / ((n : ℝ) + 2)
      have ha_pos : 0 < a := by positivity
      have ha_le : a ≤ h := by
        have h1 : (1 : ℝ) ≤ (n : ℝ) + 2 := by linarith
        exact div_le_self (le_of_lt hh) h1
      have hderiv : ∀ t ∈ Set.uIcc a h,
          HasDerivAt (fun s => 2 * Real.sqrt s) (Real.sqrt t)⁻¹ t := by
        intro t ht
        rw [Set.uIcc_of_le ha_le] at ht
        have ht_pos : 0 < t := lt_of_lt_of_le ha_pos ht.1
        have h1 : HasDerivAt (fun s : ℝ => 2 * s ^ ((1 : ℝ) / 2)) (2 * (((1 : ℝ) / 2) * t ^ ((1 : ℝ) / 2 - 1))) t :=
          (Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt ht_pos))).const_mul 2
        have hfun : (fun s : ℝ => 2 * Real.sqrt s) = fun s : ℝ => 2 * s ^ ((1 : ℝ) / 2) := by
          ext s; rw [Real.sqrt_eq_rpow]
        rw [hfun]
        convert h1 using 1
        have hrpow : t ^ ((1 : ℝ) / 2 - 1) = (Real.sqrt t)⁻¹ := by
          rw [show ((1 : ℝ) / 2 - 1) = -((1 : ℝ) / 2) by norm_num, Real.rpow_neg (le_of_lt ht_pos),
              ← Real.sqrt_eq_rpow]
        rw [hrpow]; ring
      have hcont : ContinuousOn (fun t : ℝ => (Real.sqrt t)⁻¹) (Set.Icc a h) := by
        refine ContinuousOn.inv₀ Real.continuous_sqrt.continuousOn ?_
        intro t ht
        exact ne_of_gt (Real.sqrt_pos.mpr (lt_of_lt_of_le ha_pos ht.1))
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        (hcont.intervalIntegrable_of_Icc ha_le)
      have heq_int : ∫ t in Set.Icc a h, (Real.sqrt t)⁻¹ = 2 * Real.sqrt h - 2 * Real.sqrt a := by
        rw [intervalIntegral.integral_of_le ha_le, ← MeasureTheory.integral_Icc_eq_integral_Ioc] at hftc
        exact hftc
      have hint : IntegrableOn (fun t : ℝ => (Real.sqrt t)⁻¹) (Set.Icc a h) volume :=
        hcont.integrableOn_Icc
      rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint
          (Filter.Eventually.of_forall fun t => inv_nonneg.mpr (Real.sqrt_nonneg t)), heq_int]
      apply ENNReal.ofReal_le_ofReal
      have : 0 ≤ 2 * Real.sqrt a := by positivity
      linarith
    have hunion : Set.Ioo (0 : ℝ) h ⊆ ⋃ n : ℕ, Set.Icc (h / ((n : ℝ) + 2)) h := by
      intro t ht
      rw [Set.mem_iUnion]
      obtain ⟨N, hN⟩ := exists_nat_gt (h / t)
      refine ⟨N, ?_, le_of_lt ht.2⟩
      have h1 : h / t < (N : ℝ) + 2 := by linarith
      rw [div_lt_iff₀ ht.1] at h1
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < (N : ℝ) + 2)]
      linarith
    let f_n : ℕ → ℝ → ℝ≥0∞ := fun n =>
      Set.indicator (Set.Icc (h / ((n : ℝ) + 2)) h) (fun t => ENNReal.ofReal (Real.sqrt t)⁻¹)
    have hmeas_fn : ∀ n, Measurable (f_n n) := fun n =>
      Measurable.indicator (by fun_prop) measurableSet_Icc
    have hmono_fn : Monotone f_n := by
      intro m n hmn t
      refine Set.indicator_le_indicator_of_subset ?_ (fun _ => zero_le) t
      intro x hx
      refine ⟨le_trans ?_ hx.1, hx.2⟩
      exact div_le_div_of_nonneg_left (le_of_lt hh) (by positivity)
        (by exact_mod_cast (by omega : m + 2 ≤ n + 2))
    have hle_sup : Set.indicator (Set.Ioo (0 : ℝ) h) (fun t => ENNReal.ofReal (Real.sqrt t)⁻¹) ≤
        fun t => ⨆ n, f_n n t := by
      intro t
      by_cases ht : t ∈ Set.Ioo (0 : ℝ) h
      · rw [Set.indicator_of_mem ht]
        obtain ⟨n, hn⟩ := Set.mem_iUnion.mp (hunion ht)
        exact le_iSup_of_le n (by simp only [f_n, Set.indicator_of_mem hn, le_rfl])
      · rw [Set.indicator_of_notMem ht]; exact zero_le
    calc ∫⁻ t in Set.Ioo (0 : ℝ) h, ENNReal.ofReal (Real.sqrt t)⁻¹
        = ∫⁻ t, Set.indicator (Set.Ioo (0 : ℝ) h) (fun t => ENNReal.ofReal (Real.sqrt t)⁻¹) t :=
            (lintegral_indicator measurableSet_Ioo _).symm
      _ ≤ ∫⁻ t, ⨆ n, f_n n t := lintegral_mono hle_sup
      _ = ⨆ n, ∫⁻ t, f_n n t := lintegral_iSup hmeas_fn hmono_fn
      _ = ⨆ n : ℕ, ∫⁻ t in Set.Icc (h / ((n : ℝ) + 2)) h, ENNReal.ofReal (Real.sqrt t)⁻¹ := by
            simp_rw [f_n, lintegral_indicator measurableSet_Icc]
      _ ≤ ENNReal.ofReal (2 * Real.sqrt h) := iSup_le hstep
  have hneg_int : ∫⁻ t in Set.Ioo (-h) 0, ENNReal.ofReal (Real.sqrt |t|)⁻¹ ≤
      ENNReal.ofReal (2 * Real.sqrt h) := by
    have hmap : Measure.map (fun t : ℝ => -t) (volume.restrict (Set.Ioo (-h) 0)) =
        volume.restrict (Set.Ioo (0 : ℝ) h) := by
      have h1 : (fun t : ℝ => -t) ⁻¹' Set.Ioo (0 : ℝ) h = Set.Ioo (-h) 0 := by
        ext t; simp only [Set.mem_preimage, Set.mem_Ioo]
        constructor <;> intro ⟨a, b⟩ <;> constructor <;> linarith
      rw [← h1, ← Measure.restrict_map measurable_neg measurableSet_Ioo, Measure.map_neg_eq_self (volume : Measure ℝ)]
    have hmeas : Measurable (fun t : ℝ => ENNReal.ofReal (Real.sqrt t)⁻¹) := by fun_prop
    have heq : ∫⁻ t in Set.Ioo (-h) 0, ENNReal.ofReal (Real.sqrt |t|)⁻¹ =
        ∫⁻ t in Set.Ioo (0 : ℝ) h, ENNReal.ofReal (Real.sqrt t)⁻¹ := by
      rw [← hmap, lintegral_map hmeas measurable_neg]
      refine setLIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
      rw [abs_of_neg ht.2]
    rw [heq]
    exact hpos_int
  have hpos_abs : ∫⁻ t in Set.Ioo (0 : ℝ) h, ENNReal.ofReal (Real.sqrt |t|)⁻¹ ≤
      ENNReal.ofReal (2 * Real.sqrt h) := by
    have heq : ∫⁻ t in Set.Ioo (0 : ℝ) h, ENNReal.ofReal (Real.sqrt |t|)⁻¹ =
        ∫⁻ t in Set.Ioo (0 : ℝ) h, ENNReal.ofReal (Real.sqrt t)⁻¹ :=
      setLIntegral_congr_fun measurableSet_Ioo fun t ht => by rw [abs_of_pos ht.1]
    rw [heq]
    exact hpos_int
  have hcover : Set.Icc (-h) h ⊆ Set.Ioo (-h) 0 ∪ Set.Ioo (0 : ℝ) h ∪ ({-h, 0, h} : Set ℝ) := by
    intro t ht
    by_cases h1 : t = -h
    · exact Or.inr (Or.inl h1)
    · by_cases h2 : t = 0
      · exact Or.inr (Or.inr (Or.inl h2))
      · by_cases h3 : t = h
        · exact Or.inr (Or.inr (Or.inr h3))
        · rcases lt_or_gt_of_ne h2 with hlt | hgt
          · exact Or.inl (Or.inl ⟨lt_of_le_of_ne ht.1 (Ne.symm h1), hlt⟩)
          · exact Or.inl (Or.inr ⟨hgt, lt_of_le_of_ne ht.2 h3⟩)
  have hnull : volume ({-h, 0, h} : Set ℝ) = 0 :=
    Set.Finite.measure_zero (Set.toFinite _) volume
  calc ∫⁻ t in Set.Icc (-h) h, ENNReal.ofReal (Real.sqrt |t|)⁻¹
      ≤ ∫⁻ t in Set.Ioo (-h) 0 ∪ Set.Ioo (0 : ℝ) h ∪ ({-h, 0, h} : Set ℝ),
          ENNReal.ofReal (Real.sqrt |t|)⁻¹ := lintegral_mono_set hcover
    _ ≤ ((∫⁻ t in Set.Ioo (-h) 0, ENNReal.ofReal (Real.sqrt |t|)⁻¹) +
          (∫⁻ t in Set.Ioo (0 : ℝ) h, ENNReal.ofReal (Real.sqrt |t|)⁻¹)) +
          (∫⁻ t in ({-h, 0, h} : Set ℝ), ENNReal.ofReal (Real.sqrt |t|)⁻¹) := by
        exact le_trans (lintegral_union_le _ _ _)
          (add_le_add (lintegral_union_le _ _ _) le_rfl)
    _ = (∫⁻ t in Set.Ioo (-h) 0, ENNReal.ofReal (Real.sqrt |t|)⁻¹) +
          (∫⁻ t in Set.Ioo (0 : ℝ) h, ENNReal.ofReal (Real.sqrt |t|)⁻¹) := by
        rw [setLIntegral_measure_zero _ _ hnull, add_zero]
    _ ≤ ENNReal.ofReal (2 * Real.sqrt h) + ENNReal.ofReal (2 * Real.sqrt h) :=
        add_le_add hneg_int hpos_abs
    _ = ENNReal.ofReal (4 * Real.sqrt h) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; ring

/-- Planar `1 / ‖z - w‖` disk integral bound on `ℂ`:
for every `w : ℂ` and `h > 0`, `∫⁻ z in Metric.ball w h, ofReal ‖z - w‖⁻¹ ≤ ofReal (16 * h)`. -/
theorem ball_inv_norm_lintegral_le (w : ℂ) {h : ℝ} (hh : 0 < h) :
    ∫⁻ z in Metric.ball w h, ENNReal.ofReal ‖z - w‖⁻¹ ∂(volume : Measure ℂ) ≤
      ENNReal.ofReal (16 * h) := by
  -- Step 1: Translate `z ↦ z - w` to center at `0`
  have htrans : ∫⁻ z in Metric.ball w h, ENNReal.ofReal ‖z - w‖⁻¹ ∂(volume : Measure ℂ) =
      ∫⁻ z in Metric.ball (0 : ℂ) h, ENNReal.ofReal ‖z‖⁻¹ ∂(volume : Measure ℂ) := by
    have hmp_sub := MeasureTheory.measurePreserving_sub_right (volume : Measure ℂ) w
    have hpre : (fun z : ℂ => z - w) ⁻¹' Metric.ball (0 : ℂ) h = Metric.ball w h := by
      ext z; simp [Metric.mem_ball, dist_eq_norm]
    have hmap : Measure.map (fun z : ℂ => z - w) ((volume : Measure ℂ).restrict (Metric.ball w h)) =
        (volume : Measure ℂ).restrict (Metric.ball (0 : ℂ) h) := by
      rw [← hpre, ← Measure.restrict_map (measurable_sub_const w) measurableSet_ball, hmp_sub.map_eq]
    rw [← hmap, lintegral_map (show Measurable (fun z : ℂ => ENNReal.ofReal ‖z‖⁻¹) by fun_prop)
      (measurable_sub_const w)]
  rw [htrans]
  -- Step 2: Push forward along `Complex.measurableEquivRealProd : ℂ ≃ᵐ ℝ × ℝ` preserving `volume`
  have hmp := Complex.volume_preserving_equiv_real_prod
  let S : Set (ℝ × ℝ) := Set.Icc (-h) h ×ˢ Set.Icc (-h) h
  have hsub : Metric.ball (0 : ℂ) h ⊆ Complex.measurableEquivRealProd ⁻¹' S := by
    intro z hz
    rw [Metric.mem_ball, dist_zero_right] at hz
    have hre : |z.re| ≤ h := le_trans (Complex.abs_re_le_norm z) (le_of_lt hz)
    have him : |z.im| ≤ h := le_trans (Complex.abs_im_le_norm z) (le_of_lt hz)
    exact ⟨abs_le.mp hre, abs_le.mp him⟩
  have hbox : ∫⁻ z in Metric.ball (0 : ℂ) h, ENNReal.ofReal ‖z‖⁻¹ ∂(volume : Measure ℂ) ≤
      ∫⁻ p in S, ENNReal.ofReal (Real.sqrt (p.1 ^ 2 + p.2 ^ 2))⁻¹ ∂(volume.prod volume) := by
    calc ∫⁻ z in Metric.ball (0 : ℂ) h, ENNReal.ofReal ‖z‖⁻¹ ∂(volume : Measure ℂ)
        ≤ ∫⁻ z in Complex.measurableEquivRealProd ⁻¹' S, ENNReal.ofReal ‖z‖⁻¹ ∂(volume : Measure ℂ) :=
            lintegral_mono_set hsub
      _ = ∫⁻ p in S, ENNReal.ofReal (Real.sqrt (p.1 ^ 2 + p.2 ^ 2))⁻¹ ∂(volume.prod volume) := by
            have hmeas : Measurable (fun p : ℝ × ℝ => ENNReal.ofReal (Real.sqrt (p.1 ^ 2 + p.2 ^ 2))⁻¹) := by
              fun_prop
            have hrmap : Measure.map Complex.measurableEquivRealProd ((volume : Measure ℂ).restrict (Complex.measurableEquivRealProd ⁻¹' S)) =
                (volume.prod volume).restrict S := by
              rw [← Measure.restrict_map Complex.measurableEquivRealProd.measurable (measurableSet_Icc.prod measurableSet_Icc)]
              -- Wait: `hmp.map_eq` gives `Measure.map equivRealProd volume = volume`
              rw [hmp.map_eq]
              rfl
            rw [← hrmap, lintegral_map hmeas Complex.measurableEquivRealProd.measurable]
            refine setLIntegral_congr_fun (Complex.measurableEquivRealProd.measurable (measurableSet_Icc.prod measurableSet_Icc))
              fun z _ => ?_
            simp only [Complex.measurableEquivRealProd_apply, Complex.norm_def, Complex.normSq_apply]
            ring_nf
  -- Step 3: Bound via AM-GM a.e. on `S` (axes have product measure 0) and Tonelli
  have haxes : (volume.prod volume) ({p : ℝ × ℝ | p.1 = 0 ∨ p.2 = 0}) = 0 := by
    have h1 : ({p : ℝ × ℝ | p.1 = 0 ∨ p.2 = 0}) = ({(0 : ℝ)} ×ˢ Set.univ) ∪ (Set.univ ×ˢ {(0 : ℝ)}) := by
      ext p; simp
    rw [h1]
    exact measure_union_null (by simp [Measure.prod_prod]) (by simp [Measure.prod_prod])
  have hae : ∀ᵐ p ∂((volume.prod volume).restrict S),
      ENNReal.ofReal (Real.sqrt (p.1 ^ 2 + p.2 ^ 2))⁻¹ ≤
        ENNReal.ofReal (Real.sqrt |p.1|)⁻¹ * ENNReal.ofReal (Real.sqrt |p.2|)⁻¹ := by
    have hnull_S : ((volume.prod volume).restrict S) ({p : ℝ × ℝ | p.1 = 0 ∨ p.2 = 0}) = 0 :=
      Measure.restrict_le_self _ |> fun hle => le_antisymm (le_trans hle (le_of_eq haxes)) zero_le
    filter_upwards [compl_mem_ae_iff.mpr hnull_S] with p hp
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_or] at hp
    have ham := amgm_inv_norm_le p.1 p.2 hp.1 hp.2
    have h1 : (Real.sqrt 2)⁻¹ ≤ 1 := by
      rw [inv_le_one₀ (Real.sqrt_pos.mpr (by norm_num))]
      exact Real.one_le_sqrt.mpr (by norm_num)
    have hprod_le : (Real.sqrt (p.1 ^ 2 + p.2 ^ 2))⁻¹ ≤ (Real.sqrt |p.1|)⁻¹ * (Real.sqrt |p.2|)⁻¹ := by
      have hnn : 0 ≤ (Real.sqrt |p.1|)⁻¹ * (Real.sqrt |p.2|)⁻¹ := by positivity
      calc (Real.sqrt (p.1 ^ 2 + p.2 ^ 2))⁻¹
          ≤ (Real.sqrt 2)⁻¹ * (Real.sqrt |p.1|)⁻¹ * (Real.sqrt |p.2|)⁻¹ := ham
        _ = (Real.sqrt 2)⁻¹ * ((Real.sqrt |p.1|)⁻¹ * (Real.sqrt |p.2|)⁻¹) := by ring
        _ ≤ 1 * ((Real.sqrt |p.1|)⁻¹ * (Real.sqrt |p.2|)⁻¹) := mul_le_mul_of_nonneg_right h1 hnn
        _ = (Real.sqrt |p.1|)⁻¹ * (Real.sqrt |p.2|)⁻¹ := one_mul _
    calc ENNReal.ofReal (Real.sqrt (p.1 ^ 2 + p.2 ^ 2))⁻¹
        ≤ ENNReal.ofReal ((Real.sqrt |p.1|)⁻¹ * (Real.sqrt |p.2|)⁻¹) := ENNReal.ofReal_le_ofReal hprod_le
      _ = ENNReal.ofReal (Real.sqrt |p.1|)⁻¹ * ENNReal.ofReal (Real.sqrt |p.2|)⁻¹ :=
            ENNReal.ofReal_mul (inv_nonneg.mpr (Real.sqrt_nonneg _))
  calc ∫⁻ z in Metric.ball (0 : ℂ) h, ENNReal.ofReal ‖z‖⁻¹ ∂(volume : Measure ℂ)
      ≤ ∫⁻ p in S, ENNReal.ofReal (Real.sqrt (p.1 ^ 2 + p.2 ^ 2))⁻¹ ∂(volume.prod volume) := hbox
    _ ≤ ∫⁻ p in S, ENNReal.ofReal (Real.sqrt |p.1|)⁻¹ * ENNReal.ofReal (Real.sqrt |p.2|)⁻¹
          ∂(volume.prod volume) := lintegral_mono_ae hae
    _ = (∫⁻ x in Set.Icc (-h) h, ENNReal.ofReal (Real.sqrt |x|)⁻¹) *
          (∫⁻ y in Set.Icc (-h) h, ENNReal.ofReal (Real.sqrt |y|)⁻¹) := by
        rw [← Measure.prod_restrict]; exact lintegral_prod_mul (f := fun x : ℝ => ENNReal.ofReal (Real.sqrt |x|)⁻¹) (g := fun y : ℝ => ENNReal.ofReal (Real.sqrt |y|)⁻¹) (show Measurable (fun x : ℝ => ENNReal.ofReal (Real.sqrt |x|)⁻¹) by fun_prop).aemeasurable (show Measurable (fun y : ℝ => ENNReal.ofReal (Real.sqrt |y|)⁻¹) by fun_prop).aemeasurable
    _ ≤ ENNReal.ofReal (4 * Real.sqrt h) * ENNReal.ofReal (4 * Real.sqrt h) :=
        mul_le_mul' (lintegral_inv_sqrt_abs_Icc h hh) (lintegral_inv_sqrt_abs_Icc h hh)
    _ = ENNReal.ofReal (16 * h) := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1
        have hsq : Real.sqrt h * Real.sqrt h = h := Real.mul_self_sqrt (le_of_lt hh)
        nlinarith

/-- Planar `L¹` smoothing error bound for the Cauchy transform via `HolomorphicObstruction.chi`:
if `‖C ν z - C_h ν z‖ ≤ ∫ w, ‖(z - w)⁻¹ - χ_h(z - w)‖ ∂ν`, then
`∫⁻ z in K₀, ofReal ‖C ν z - C_h ν z‖ ∂volume ≤ ofReal (32 * h) * ν Set.univ`. -/
theorem cauchy_chi_L1_error_bound (ν : Measure ℂ) [SFinite ν] {K₀ : Set ℂ} (_hK₀ : MeasurableSet K₀)
    {h : ℝ} (hh : 0 < h)
    (C_ν C_h_ν : ℂ → ℂ)
    (hpt : ∀ᵐ z ∂((volume : Measure ℂ).restrict K₀), ENNReal.ofReal ‖C_ν z - C_h_ν z‖ ≤
      ∫⁻ w : ℂ, ENNReal.ofReal ‖HolomorphicObstruction.chi h (z - w) - (z - w)⁻¹‖ ∂ν) :
    ∫⁻ z in K₀, ENNReal.ofReal ‖C_ν z - C_h_ν z‖ ∂(volume : Measure ℂ) ≤
      ENNReal.ofReal (32 * h) * ν Set.univ := by
  have hmeas_diff : Measurable (fun p : ℂ × ℂ =>
      ENNReal.ofReal ‖HolomorphicObstruction.chi h (p.1 - p.2) - (p.1 - p.2)⁻¹‖) := by
    have hchi : Measurable (HolomorphicObstruction.chi h) :=
      (HolomorphicObstruction.chi_continuous hh).measurable
    fun_prop
  calc ∫⁻ z in K₀, ENNReal.ofReal ‖C_ν z - C_h_ν z‖ ∂(volume : Measure ℂ)
      ≤ ∫⁻ z in K₀, ∫⁻ w : ℂ,
          ENNReal.ofReal ‖HolomorphicObstruction.chi h (z - w) - (z - w)⁻¹‖ ∂ν ∂(volume : Measure ℂ) :=
          lintegral_mono_ae hpt
    _ ≤ ∫⁻ z : ℂ, ∫⁻ w : ℂ,
          ENNReal.ofReal ‖HolomorphicObstruction.chi h (z - w) - (z - w)⁻¹‖ ∂ν ∂(volume : Measure ℂ) :=
          setLIntegral_le_lintegral _ _
    _ = ∫⁻ w : ℂ, ∫⁻ z : ℂ,
          ENNReal.ofReal ‖HolomorphicObstruction.chi h (z - w) - (z - w)⁻¹‖ ∂(volume : Measure ℂ) ∂ν :=
          lintegral_lintegral_swap hmeas_diff.aemeasurable
    _ ≤ ∫⁻ _w : ℂ, ENNReal.ofReal (32 * h) ∂ν := by
          refine lintegral_mono fun w => ?_
          have hball_ae : ∀ᵐ z ∂(volume : Measure ℂ),
              ENNReal.ofReal ‖HolomorphicObstruction.chi h (z - w) - (z - w)⁻¹‖ ≤
                Set.indicator (Metric.ball w h) (fun z => ENNReal.ofReal (2 * ‖z - w‖⁻¹)) z := by
            filter_upwards [compl_mem_ae_iff.mpr (measure_singleton w)] with z hz_ne
            have hzw_pos : 0 < ‖z - w‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hz_ne)
            have hbd := HolomorphicObstruction.chi_sub_inv_bound hh (z - w)
            by_cases hz : z ∈ Metric.ball w h
            · rw [Set.indicator_of_mem hz]
              have hlt : ‖z - w‖ < h := by simpa [Metric.mem_ball, dist_eq_norm] using hz
              have hle := hbd.2 hzw_pos hlt
              exact ENNReal.ofReal_le_ofReal (by linarith [div_eq_mul_inv (2 : ℝ) ‖z - w‖])
            · rw [Set.indicator_of_notMem hz]
              have hge : h ≤ ‖z - w‖ := not_lt.mp (by simpa [Metric.mem_ball, dist_eq_norm] using hz)
              rw [hbd.1 hge, norm_zero, ENNReal.ofReal_zero]
          calc ∫⁻ z : ℂ, ENNReal.ofReal ‖HolomorphicObstruction.chi h (z - w) - (z - w)⁻¹‖
                  ∂(volume : Measure ℂ)
              ≤ ∫⁻ z : ℂ, Set.indicator (Metric.ball w h)
                  (fun z => ENNReal.ofReal (2 * ‖z - w‖⁻¹)) z ∂(volume : Measure ℂ) :=
                  lintegral_mono_ae hball_ae
            _ = ∫⁻ z in Metric.ball w h, ENNReal.ofReal (2 * ‖z - w‖⁻¹) ∂(volume : Measure ℂ) :=
                  lintegral_indicator measurableSet_ball _
            _ = ENNReal.ofReal 2 * ∫⁻ z in Metric.ball w h, ENNReal.ofReal ‖z - w‖⁻¹ ∂(volume : Measure ℂ) := by
                  simp_rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
                  exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
            _ ≤ ENNReal.ofReal 2 * ENNReal.ofReal (16 * h) :=
                  mul_le_mul_of_nonneg_left (ball_inv_norm_lintegral_le w hh) zero_le
            _ = ENNReal.ofReal (32 * h) := by
                  rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]; congr 1; ring
    _ = ENNReal.ofReal (32 * h) * ν Set.univ := lintegral_const _

#print axioms amgm_inv_norm_le
#print axioms lintegral_inv_sqrt_abs_Icc
#print axioms ball_inv_norm_lintegral_le
#print axioms cauchy_chi_L1_error_bound

/-- From `χ_h` smoothing (`cauchy_chi_L1_error_bound`), uniform mass bound,
`L¹(K₀)` convergence of smoothed transforms `C_h ρ_k → C_h ρ` for each `h > 0`,
and `F' - C ρ_k → 0` in `L¹(K₀)`, derives `C ρ =ᵐ[volume.restrict K₀] F'`. -/
theorem cauchy_L1_limit_ae_eq {K₀ : Set ℂ} (hK₀ : MeasurableSet K₀)
    (ρ_seq : ℕ → Measure ℂ) (ρ : Measure ℂ)
    [∀ k, SFinite (ρ_seq k)] [SFinite ρ]
    {M : ℝ} (hM : 0 ≤ M)
    (hρ_seq_mass : ∀ k, ρ_seq k Set.univ ≤ ENNReal.ofReal M)
    (hρ_mass : ρ Set.univ ≤ ENNReal.ofReal M)
    (F' C_ρ : ℂ → ℂ) (C_ρ_seq : ℕ → ℂ → ℂ)
    (C_h_ρ : ℝ → ℂ → ℂ) (C_h_ρ_seq : ℝ → ℕ → ℂ → ℂ)
    (hmeas_F : Measurable F') (hmeas_C : Measurable C_ρ) (hmeas_seq : ∀ k, Measurable (C_ρ_seq k)) (hmeas_chi : ∀ h, Measurable (C_h_ρ h)) (hmeas_chi_seq : ∀ h k, Measurable (C_h_ρ_seq h k))
    (hpt_ρ : ∀ h > 0, ∀ᵐ z ∂((volume : Measure ℂ).restrict K₀), ENNReal.ofReal ‖C_ρ z - C_h_ρ h z‖ ≤
      ∫⁻ w : ℂ, ENNReal.ofReal ‖HolomorphicObstruction.chi h (z - w) - (z - w)⁻¹‖ ∂ρ)
    (hpt_seq : ∀ h > 0, ∀ k, ∀ᵐ z ∂((volume : Measure ℂ).restrict K₀), ENNReal.ofReal ‖C_ρ_seq k z - C_h_ρ_seq h k z‖ ≤
      ∫⁻ w : ℂ, ENNReal.ofReal ‖HolomorphicObstruction.chi h (z - w) - (z - w)⁻¹‖ ∂(ρ_seq k))
    -- Smoothed `L¹(K₀)` convergence for each fixed `h > 0` (from weak convergence + DCT):
    (hchi_conv : ∀ h > 0, ∀ ε > 0, ∃ N : ℕ, ∀ k ≥ N,
      ∫⁻ z in K₀, ENNReal.ofReal ‖C_h_ρ_seq h k z - C_h_ρ h z‖ ∂(volume : Measure ℂ) ≤
        ENNReal.ofReal ε)
    -- Contradiction hypothesis `F' - C ρ_k → 0` in `L¹(K₀)`:
    (hF_conv : ∀ ε > 0, ∃ N : ℕ, ∀ k ≥ N,
      ∫⁻ z in K₀, ENNReal.ofReal ‖F' z - C_ρ_seq k z‖ ∂(volume : Measure ℂ) ≤
        ENNReal.ofReal ε) :
    F' =ᵐ[(volume : Measure ℂ).restrict K₀] C_ρ := by
  have hzero : ∫⁻ z in K₀, ENNReal.ofReal ‖F' z - C_ρ z‖ ∂(volume : Measure ℂ) = 0 := by
    refine le_antisymm ?_ zero_le
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
    rw [zero_add]
    set e : ℝ := (ε : ℝ)
    have he_pos : 0 < e := NNReal.coe_pos.mpr hε
    set h : ℝ := e / (128 * (M + 1))
    have hh : 0 < h := by positivity
    obtain ⟨N₁, hN₁⟩ := hchi_conv h hh (e / 4) (by positivity)
    obtain ⟨N₂, hN₂⟩ := hF_conv (e / 4) (by positivity)
    set k := max N₁ N₂
    have htri : ∀ z ∈ K₀, ENNReal.ofReal ‖F' z - C_ρ z‖ ≤
        ENNReal.ofReal ‖F' z - C_ρ_seq k z‖ +
        ENNReal.ofReal ‖C_ρ_seq k z - C_h_ρ_seq h k z‖ +
        ENNReal.ofReal ‖C_h_ρ_seq h k z - C_h_ρ h z‖ +
        ENNReal.ofReal ‖C_ρ z - C_h_ρ h z‖ := by
      intro z _
      have h1 : ‖F' z - C_ρ z‖ ≤
          ‖F' z - C_ρ_seq k z‖ + ‖C_ρ_seq k z - C_h_ρ_seq h k z‖ +
          ‖C_h_ρ_seq h k z - C_h_ρ h z‖ + ‖C_ρ z - C_h_ρ h z‖ := by
        have hdecomp : F' z - C_ρ z =
            (F' z - C_ρ_seq k z) + (C_ρ_seq k z - C_h_ρ_seq h k z) +
            (C_h_ρ_seq h k z - C_h_ρ h z) - (C_ρ z - C_h_ρ h z) := by ring
        rw [hdecomp]
        calc ‖(F' z - C_ρ_seq k z) + (C_ρ_seq k z - C_h_ρ_seq h k z) +
                (C_h_ρ_seq h k z - C_h_ρ h z) - (C_ρ z - C_h_ρ h z)‖
            ≤ ‖(F' z - C_ρ_seq k z) + (C_ρ_seq k z - C_h_ρ_seq h k z) +
                (C_h_ρ_seq h k z - C_h_ρ h z)‖ + ‖C_ρ z - C_h_ρ h z‖ := norm_sub_le _ _
          _ ≤ ‖(F' z - C_ρ_seq k z) + (C_ρ_seq k z - C_h_ρ_seq h k z)‖ +
                ‖C_h_ρ_seq h k z - C_h_ρ h z‖ + ‖C_ρ z - C_h_ρ h z‖ :=
                add_le_add (norm_add_le _ _) le_rfl
          _ ≤ ‖F' z - C_ρ_seq k z‖ + ‖C_ρ_seq k z - C_h_ρ_seq h k z‖ +
                ‖C_h_ρ_seq h k z - C_h_ρ h z‖ + ‖C_ρ z - C_h_ρ h z‖ :=
                add_le_add (add_le_add (norm_add_le _ _) le_rfl) le_rfl
      calc ENNReal.ofReal ‖F' z - C_ρ z‖
          ≤ ENNReal.ofReal (‖F' z - C_ρ_seq k z‖ + ‖C_ρ_seq k z - C_h_ρ_seq h k z‖ +
              ‖C_h_ρ_seq h k z - C_h_ρ h z‖ + ‖C_ρ z - C_h_ρ h z‖) := ENNReal.ofReal_le_ofReal h1
        _ ≤ ENNReal.ofReal (‖F' z - C_ρ_seq k z‖ + ‖C_ρ_seq k z - C_h_ρ_seq h k z‖ +
              ‖C_h_ρ_seq h k z - C_h_ρ h z‖) + ENNReal.ofReal ‖C_ρ z - C_h_ρ h z‖ :=
              ENNReal.ofReal_add_le
        _ ≤ (ENNReal.ofReal (‖F' z - C_ρ_seq k z‖ + ‖C_ρ_seq k z - C_h_ρ_seq h k z‖) +
              ENNReal.ofReal ‖C_h_ρ_seq h k z - C_h_ρ h z‖) + ENNReal.ofReal ‖C_ρ z - C_h_ρ h z‖ :=
              add_le_add ENNReal.ofReal_add_le le_rfl
        _ ≤ ((ENNReal.ofReal ‖F' z - C_ρ_seq k z‖ + ENNReal.ofReal ‖C_ρ_seq k z - C_h_ρ_seq h k z‖) +
              ENNReal.ofReal ‖C_h_ρ_seq h k z - C_h_ρ h z‖) + ENNReal.ofReal ‖C_ρ z - C_h_ρ h z‖ :=
              add_le_add (add_le_add ENNReal.ofReal_add_le le_rfl) le_rfl
    have hb1 : ∫⁻ z in K₀, ENNReal.ofReal ‖F' z - C_ρ_seq k z‖ ∂(volume : Measure ℂ) ≤
        ENNReal.ofReal (e / 4) := hN₂ k (le_max_right _ _)
    have hb2 : ∫⁻ z in K₀, ENNReal.ofReal ‖C_ρ_seq k z - C_h_ρ_seq h k z‖ ∂(volume : Measure ℂ) ≤
        ENNReal.ofReal (e / 4) := by
      calc ∫⁻ z in K₀, ENNReal.ofReal ‖C_ρ_seq k z - C_h_ρ_seq h k z‖ ∂(volume : Measure ℂ)
          ≤ ENNReal.ofReal (32 * h) * ρ_seq k Set.univ :=
              cauchy_chi_L1_error_bound (ρ_seq k) hK₀ hh _ _ (hpt_seq h hh k)
        _ ≤ ENNReal.ofReal (32 * h) * ENNReal.ofReal M :=
              mul_le_mul_of_nonneg_left (hρ_seq_mass k) zero_le
        _ = ENNReal.ofReal (32 * h * M) := (ENNReal.ofReal_mul (by positivity)).symm
        _ ≤ ENNReal.ofReal (e / 4) := by
              apply ENNReal.ofReal_le_ofReal
              have hM1 : 0 < M + 1 := by linarith
              have : 32 * h * M = (e / 4) * (M / (M + 1)) := by dsimp only [h]; field_simp; ring
              rw [this]
              have hle1 : M / (M + 1) ≤ 1 := (div_le_one hM1).mpr (by linarith)
              nlinarith
    have hb3 : ∫⁻ z in K₀, ENNReal.ofReal ‖C_h_ρ_seq h k z - C_h_ρ h z‖ ∂(volume : Measure ℂ) ≤
        ENNReal.ofReal (e / 4) := hN₁ k (le_max_left _ _)
    have hb4 : ∫⁻ z in K₀, ENNReal.ofReal ‖C_ρ z - C_h_ρ h z‖ ∂(volume : Measure ℂ) ≤
        ENNReal.ofReal (e / 4) := by
      calc ∫⁻ z in K₀, ENNReal.ofReal ‖C_ρ z - C_h_ρ h z‖ ∂(volume : Measure ℂ)
          ≤ ENNReal.ofReal (32 * h) * ρ Set.univ :=
              cauchy_chi_L1_error_bound ρ hK₀ hh _ _ (hpt_ρ h hh)
        _ ≤ ENNReal.ofReal (32 * h) * ENNReal.ofReal M :=
              mul_le_mul_of_nonneg_left hρ_mass zero_le
        _ = ENNReal.ofReal (32 * h * M) := (ENNReal.ofReal_mul (by positivity)).symm
        _ ≤ ENNReal.ofReal (e / 4) := by
              apply ENNReal.ofReal_le_ofReal
              have hM1 : 0 < M + 1 := by linarith
              have : 32 * h * M = (e / 4) * (M / (M + 1)) := by dsimp only [h]; field_simp; ring
              rw [this]
              have hle1 : M / (M + 1) ≤ 1 := (div_le_one hM1).mpr (by linarith)
              nlinarith
    have hm1 : Measurable (fun z => ENNReal.ofReal ‖F' z - C_ρ_seq k z‖) := by
      exact ENNReal.measurable_ofReal.comp (continuous_norm.measurable.comp (hmeas_F.sub (hmeas_seq k)))
    have hm2 : Measurable (fun z => ENNReal.ofReal ‖C_ρ_seq k z - C_h_ρ_seq h k z‖) := by
      exact ENNReal.measurable_ofReal.comp (continuous_norm.measurable.comp ((hmeas_seq k).sub (hmeas_chi_seq h k)))
    have hm3 : Measurable (fun z => ENNReal.ofReal ‖C_h_ρ_seq h k z - C_h_ρ h z‖) := by
      exact ENNReal.measurable_ofReal.comp (continuous_norm.measurable.comp ((hmeas_chi_seq h k).sub (hmeas_chi h)))
    have hm4 : Measurable (fun z => ENNReal.ofReal ‖C_ρ z - C_h_ρ h z‖) := by
      exact ENNReal.measurable_ofReal.comp (continuous_norm.measurable.comp (hmeas_C.sub (hmeas_chi h)))
    calc ∫⁻ z in K₀, ENNReal.ofReal ‖F' z - C_ρ z‖ ∂(volume : Measure ℂ)
        ≤ ∫⁻ z in K₀, (ENNReal.ofReal ‖F' z - C_ρ_seq k z‖ +
            ENNReal.ofReal ‖C_ρ_seq k z - C_h_ρ_seq h k z‖ +
            ENNReal.ofReal ‖C_h_ρ_seq h k z - C_h_ρ h z‖ +
            ENNReal.ofReal ‖C_ρ z - C_h_ρ h z‖) ∂(volume : Measure ℂ) :=
            setLIntegral_mono' hK₀ htri
      _ = (∫⁻ z in K₀, ENNReal.ofReal ‖F' z - C_ρ_seq k z‖ ∂(volume : Measure ℂ)) +
          (∫⁻ z in K₀, ENNReal.ofReal ‖C_ρ_seq k z - C_h_ρ_seq h k z‖ ∂(volume : Measure ℂ)) +
          (∫⁻ z in K₀, ENNReal.ofReal ‖C_h_ρ_seq h k z - C_h_ρ h z‖ ∂(volume : Measure ℂ)) +
          (∫⁻ z in K₀, ENNReal.ofReal ‖C_ρ z - C_h_ρ h z‖ ∂(volume : Measure ℂ)) := by
            rw [lintegral_add_right _ hm4, lintegral_add_right _ hm3, lintegral_add_right _ hm2]
      _ ≤ ENNReal.ofReal (e / 4) + ENNReal.ofReal (e / 4) + ENNReal.ofReal (e / 4) + ENNReal.ofReal (e / 4) :=
            add_le_add (add_le_add (add_le_add hb1 hb2) hb3) hb4
      _ = ENNReal.ofReal e := by
            rw [← ENNReal.ofReal_add (by positivity) (by positivity),
                ← ENNReal.ofReal_add (by positivity) (by positivity),
                ← ENNReal.ofReal_add (by positivity) (by positivity)]
            congr 1; ring
      _ = (ε : ℝ≥0∞) := ENNReal.ofReal_coe_nnreal
  have hmeas_diff : Measurable (fun z => ENNReal.ofReal ‖F' z - C_ρ z‖) :=
    ENNReal.measurable_ofReal.comp (continuous_norm.measurable.comp (hmeas_F.sub hmeas_C))
  have hae0 := (lintegral_eq_zero_iff hmeas_diff).mp hzero
  filter_upwards [hae0] with z hz
  have hnorm0 : ‖F' z - C_ρ z‖ = 0 :=
    le_antisymm (ENNReal.ofReal_eq_zero.mp hz) (norm_nonneg _)
  exact sub_eq_zero.mp (norm_eq_zero.mp hnorm0)

#print axioms cauchy_L1_limit_ae_eq

/-! ### Part 2: Rectangular Cauchy–Pompeiu Theorem via 1D FTC + Fubini -/

/-- Separable polynomial 1D bump function vanishing to order 2 at `a` and `b`. -/
def bump1D (a b t : ℝ) : ℝ := (t - a) ^ 2 * (b - t) ^ 2

/-- Derivative of `bump1D a b`. -/
def bump1D' (a b t : ℝ) : ℝ := 2 * (t - a) * (b - t) ^ 2 - 2 * (t - a) ^ 2 * (b - t)

lemma bump1D_left (a b : ℝ) : bump1D a b a = 0 := by simp [bump1D]
lemma bump1D_right (a b : ℝ) : bump1D a b b = 0 := by simp [bump1D]

lemma bump1D_nonneg (a b t : ℝ) : 0 ≤ bump1D a b t := by
  unfold bump1D; positivity

lemma bump1D_pos {a b t : ℝ} (ha : a < t) (hb : t < b) : 0 < bump1D a b t := by
  unfold bump1D
  have h1 : 0 < t - a := sub_pos.mpr ha
  have h2 : 0 < b - t := sub_pos.mpr hb
  positivity

lemma hasDerivAt_bump1D (a b t : ℝ) : HasDerivAt (bump1D a b) (bump1D' a b t) t := by
  unfold bump1D bump1D'
  have h1 : HasDerivAt (fun s : ℝ => (s - a) ^ 2) (2 * (t - a) ^ 1 * 1) t :=
    ((hasDerivAt_id t).sub_const a).pow 2
  have h2 : HasDerivAt (fun s : ℝ => (b - s) ^ 2) (2 * (b - t) ^ 1 * (-1)) t := by
    have hsub : HasDerivAt (fun s : ℝ => b - s) (-1) t := by
      simpa [sub_eq_add_neg] using ((hasDerivAt_id t).neg).const_add b
    exact hsub.pow 2
  exact (h1.fun_mul h2).congr_deriv (by ring)

/-- 2D polynomial bump `φ(x + iy) = bump1D x₁ x₂ x * bump1D y₁ y₂ y`. -/
def bump2D (x₁ x₂ y₁ y₂ : ℝ) (z : ℂ) : ℝ :=
  bump1D x₁ x₂ z.re * bump1D y₁ y₂ z.im

/-- Wirtinger derivative `∂_{z̄} φ = (∂_x φ + i ∂_y φ) / 2`. -/
noncomputable def dbarBump2D (x₁ x₂ y₁ y₂ : ℝ) (z : ℂ) : ℂ :=
  (((bump1D' x₁ x₂ z.re * bump1D y₁ y₂ z.im : ℝ) : ℂ) +
    Complex.I * ((bump1D x₁ x₂ z.re * bump1D' y₁ y₂ z.im : ℝ) : ℂ)) / 2

lemma bump2D_nonneg (x₁ x₂ y₁ y₂ : ℝ) (z : ℂ) : 0 ≤ bump2D x₁ x₂ y₁ y₂ z :=
  mul_nonneg (bump1D_nonneg _ _ _) (bump1D_nonneg _ _ _)

lemma bump2D_pos {x₁ x₂ y₁ y₂ : ℝ} {z : ℂ}
    (hx₁ : x₁ < z.re) (hx₂ : z.re < x₂) (hy₁ : y₁ < z.im) (hy₂ : z.im < y₂) :
    0 < bump2D x₁ x₂ y₁ y₂ z :=
  mul_pos (bump1D_pos hx₁ hx₂) (bump1D_pos hy₁ hy₂)

/-- General rectangular Green–Pompeiu identity via 1D FTC + Fubini:
on any closed rectangle `[a, b] × [c, d]` where `F : ℂ → ℂ` is complex-differentiable
with continuous derivative,
`∫_a^b ∫_c^d F(x + iy) ∂_{z̄} φ(x + iy) dy dx` equals half the boundary integral
`∫_c^d [(F φ)(b + iy) - (F φ)(a + iy)] dy + i ∫_a^b [(F φ)(x + id) - (F φ)(x + ic)] dx`. -/
theorem rect_dbar_subrect_boundary {x₁ x₂ y₁ y₂ a b c d : ℝ}
    (hab : a ≤ b) (hcd : c ≤ d)
    {F : ℂ → ℂ}
    (hF_diff : ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc c d,
      DifferentiableAt ℂ F ((x : ℂ) + (y : ℂ) * Complex.I))
    (hF_cont : ContinuousOn (fun p : ℝ × ℝ => F ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I))
      (Set.Icc a b ×ˢ Set.Icc c d))
    (hF'_cont : ContinuousOn (fun p : ℝ × ℝ => deriv F ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I))
      (Set.Icc a b ×ˢ Set.Icc c d)) :
    (∫ x in a..b, ∫ y in c..d,
        F ((x : ℂ) + (y : ℂ) * Complex.I) * dbarBump2D x₁ x₂ y₁ y₂ ((x : ℂ) + (y : ℂ) * Complex.I)) =
      ((∫ y in c..d,
          (F ((b : ℂ) + (y : ℂ) * Complex.I) * (bump2D x₁ x₂ y₁ y₂ ((b : ℂ) + (y : ℂ) * Complex.I) : ℂ) -
           F ((a : ℂ) + (y : ℂ) * Complex.I) * (bump2D x₁ x₂ y₁ y₂ ((a : ℂ) + (y : ℂ) * Complex.I) : ℂ))) +
       Complex.I * (∫ x in a..b,
          (F ((x : ℂ) + (d : ℂ) * Complex.I) * (bump2D x₁ x₂ y₁ y₂ ((x : ℂ) + (d : ℂ) * Complex.I) : ℂ) -
           F ((x : ℂ) + (c : ℂ) * Complex.I) * (bump2D x₁ x₂ y₁ y₂ ((x : ℂ) + (c : ℂ) * Complex.I) : ℂ)))) / 2 := by
  let φ : ℝ → ℝ → ℂ := fun x y => ((bump1D x₁ x₂ x * bump1D y₁ y₂ y : ℝ) : ℂ)
  let dxU : ℝ → ℝ → ℂ := fun x y =>
    deriv F ((x : ℂ) + (y : ℂ) * Complex.I) * φ x y +
      F ((x : ℂ) + (y : ℂ) * Complex.I) * ((bump1D' x₁ x₂ x * bump1D y₁ y₂ y : ℝ) : ℂ)
  let dyU : ℝ → ℝ → ℂ := fun x y =>
    Complex.I * deriv F ((x : ℂ) + (y : ℂ) * Complex.I) * φ x y +
      F ((x : ℂ) + (y : ℂ) * Complex.I) * ((bump1D x₁ x₂ x * bump1D' y₁ y₂ y : ℝ) : ℂ)
  have hφ_eq : ∀ x y : ℝ, (bump2D x₁ x₂ y₁ y₂ ((x : ℂ) + (y : ℂ) * Complex.I) : ℂ) = φ x y := by
    intro x y; simp [bump2D, φ]
  have hdbar_eq : ∀ x y : ℝ,
      2 * (F ((x : ℂ) + (y : ℂ) * Complex.I) * dbarBump2D x₁ x₂ y₁ y₂ ((x : ℂ) + (y : ℂ) * Complex.I)) =
        dxU x y + Complex.I * dyU x y := by
    intro x y
    dsimp only [dbarBump2D, dxU, dyU, φ]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero,
      Complex.add_im, Complex.mul_im, zero_add]
    ring_nf
    rw [Complex.I_sq]
    ring
  -- Continuity of `dxU` and `dyU` on `[a, b] × [c, d]`
  have hdxU_cont : ContinuousOn (fun p : ℝ × ℝ => dxU p.1 p.2) (Set.Icc a b ×ˢ Set.Icc c d) := by
    refine (hF'_cont.mul ?_).add (hF_cont.mul ?_)
    · exact (Complex.continuous_ofReal.comp ((continuous_fst.sub continuous_const |>.pow 2 |>.mul
        (continuous_const.sub continuous_fst |>.pow 2)).mul
        (continuous_snd.sub continuous_const |>.pow 2 |>.mul
        (continuous_const.sub continuous_snd |>.pow 2)))).continuousOn
    · unfold bump1D' bump1D
      fun_prop
  have hdyU_cont : ContinuousOn (fun p : ℝ × ℝ => dyU p.1 p.2) (Set.Icc a b ×ˢ Set.Icc c d) := by
    refine ((continuousOn_const.mul hF'_cont).mul ?_).add (hF_cont.mul ?_)
    · dsimp only [φ]; unfold bump1D; fun_prop
    · unfold bump1D' bump1D; fun_prop
  -- 1D FTC in `x` for each fixed `y ∈ [c, d]`
  have hftc_x : ∀ y ∈ Set.Icc c d,
      (∫ x in a..b, dxU x y) =
        F ((b : ℂ) + (y : ℂ) * Complex.I) * φ b y - F ((a : ℂ) + (y : ℂ) * Complex.I) * φ a y := by
    intro y hy
    have hderiv_x : ∀ x ∈ Set.uIcc a b,
        HasDerivAt (fun t : ℝ => F ((t : ℂ) + (y : ℂ) * Complex.I) * φ t y) (dxU x y) x := by
      intro x hx
      rw [Set.uIcc_of_le hab] at hx
      have hz : HasDerivAt (fun t : ℝ => (t : ℂ) + (y : ℂ) * Complex.I) 1 x := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).add_const ((y : ℂ) * Complex.I)
      have hF1 : HasDerivAt (fun t : ℝ => F ((t : ℂ) + (y : ℂ) * Complex.I))
          (deriv F ((x : ℂ) + (y : ℂ) * Complex.I)) x := by
        have := (hF_diff x hx y hy).hasDerivAt.scomp x hz
        simpa [Function.comp_def] using this
      have hφ1 : HasDerivAt (fun t : ℝ => φ t y) ((bump1D' x₁ x₂ x * bump1D y₁ y₂ y : ℝ) : ℂ) x := by
        have hreal : HasDerivAt (fun t : ℝ => bump1D x₁ x₂ t * bump1D y₁ y₂ y)
            (bump1D' x₁ x₂ x * bump1D y₁ y₂ y) x :=
          (hasDerivAt_bump1D x₁ x₂ x).mul_const _
        exact hreal.ofReal_comp
      exact hF1.fun_mul hφ1
    have hint_x : IntervalIntegrable (fun x => dxU x y) volume a b := by
      refine (hdxU_cont.comp (continuous_id.prodMk continuous_const).continuousOn
        (fun x hx => ⟨hx, hy⟩)).intervalIntegrable_of_Icc hab
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_x hint_x
  -- 1D FTC in `y` for each fixed `x ∈ [a, b]`
  have hftc_y : ∀ x ∈ Set.Icc a b,
      (∫ y in c..d, dyU x y) =
        F ((x : ℂ) + (d : ℂ) * Complex.I) * φ x d - F ((x : ℂ) + (c : ℂ) * Complex.I) * φ x c := by
    intro x hx
    have hderiv_y : ∀ y ∈ Set.uIcc c d,
        HasDerivAt (fun s : ℝ => F ((x : ℂ) + (s : ℂ) * Complex.I) * φ x s) (dyU x y) y := by
      intro y hy
      rw [Set.uIcc_of_le hcd] at hy
      have hz : HasDerivAt (fun s : ℝ => (x : ℂ) + (s : ℂ) * Complex.I) Complex.I y := by
        have h1 : HasDerivAt (fun s : ℝ => (s : ℂ) * Complex.I) (1 * Complex.I) y :=
          (Complex.ofRealCLM.hasDerivAt (x := y)).mul_const Complex.I
        simpa using h1.const_add (x : ℂ)
      have hF1 : HasDerivAt (fun s : ℝ => F ((x : ℂ) + (s : ℂ) * Complex.I))
          (Complex.I * deriv F ((x : ℂ) + (y : ℂ) * Complex.I)) y := by
        have := (hF_diff x hx y hy).hasDerivAt.scomp y hz
        simpa [Function.comp_def, mul_comm] using this
      have hφ1 : HasDerivAt (fun s : ℝ => φ x s) ((bump1D x₁ x₂ x * bump1D' y₁ y₂ y : ℝ) : ℂ) y := by
        have hreal : HasDerivAt (fun s : ℝ => bump1D x₁ x₂ x * bump1D y₁ y₂ s)
            (bump1D x₁ x₂ x * bump1D' y₁ y₂ y) y :=
          (hasDerivAt_bump1D y₁ y₂ y).const_mul _
        exact hreal.ofReal_comp
      exact hF1.fun_mul hφ1
    have hint_y : IntervalIntegrable (fun y => dyU x y) volume c d := by
      refine (hdyU_cont.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun y hy => ⟨hx, hy⟩)).intervalIntegrable_of_Icc hcd
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_y hint_y
  have hprod_dx : Integrable (fun p : ℝ × ℝ => dxU p.1 p.2)
      ((volume.restrict (Set.Ioc a b)).prod (volume.restrict (Set.Ioc c d))) := by
    rw [Measure.prod_restrict]
    exact (hdxU_cont.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
  have hprod_dy : Integrable (fun p : ℝ × ℝ => dyU p.1 p.2)
      ((volume.restrict (Set.Ioc a b)).prod (volume.restrict (Set.Ioc c d))) := by
    rw [Measure.prod_restrict]
    exact (hdyU_cont.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
  have hswap : (∫ x in a..b, ∫ y in c..d, dxU x y) = ∫ y in c..d, ∫ x in a..b, dxU x y := by
    simp_rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hcd]
    exact MeasureTheory.integral_integral_swap hprod_dx
  -- Combine via linearity
  have h2 : 2 * (∫ x in a..b, ∫ y in c..d,
      F ((x : ℂ) + (y : ℂ) * Complex.I) * dbarBump2D x₁ x₂ y₁ y₂ ((x : ℂ) + (y : ℂ) * Complex.I)) =
      (∫ y in c..d, (F ((b : ℂ) + (y : ℂ) * Complex.I) * φ b y - F ((a : ℂ) + (y : ℂ) * Complex.I) * φ a y)) +
      Complex.I * (∫ x in a..b, (F ((x : ℂ) + (d : ℂ) * Complex.I) * φ x d - F ((x : ℂ) + (c : ℂ) * Complex.I) * φ x c)) := by
    have hinner : ∀ x ∈ Set.Icc a b,
        2 * (∫ y in c..d, F ((x : ℂ) + (y : ℂ) * Complex.I) * dbarBump2D x₁ x₂ y₁ y₂ ((x : ℂ) + (y : ℂ) * Complex.I)) =
          (∫ y in c..d, dxU x y) + Complex.I * (∫ y in c..d, dyU x y) := by
      intro x hx
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
      have hint1 : IntervalIntegrable (fun y => dxU x y) volume c d :=
        (hdxU_cont.comp (continuous_const.prodMk continuous_id).continuousOn
          (fun y hy => ⟨hx, hy⟩)).intervalIntegrable_of_Icc hcd
      have hint2 : IntervalIntegrable (fun y => Complex.I * dyU x y) volume c d :=
        ((hdyU_cont.comp (continuous_const.prodMk continuous_id).continuousOn
          (fun y hy => ⟨hx, hy⟩)).intervalIntegrable_of_Icc hcd).const_mul _
      rw [← intervalIntegral.integral_add hint1 hint2]
      exact intervalIntegral.integral_congr fun y _ => hdbar_eq x y
    rw [← intervalIntegral.integral_const_mul]
    have hcongr1 : (∫ x in a..b, 2 * ∫ y in c..d,
          F ((x : ℂ) + (y : ℂ) * Complex.I) * dbarBump2D x₁ x₂ y₁ y₂ ((x : ℂ) + (y : ℂ) * Complex.I)) =
        ∫ x in a..b, ((∫ y in c..d, dxU x y) + Complex.I * (∫ y in c..d, dyU x y)) := by
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [Set.uIcc_of_le hab] at hx
      exact hinner x hx
    rw [hcongr1]
    have hint_X : IntervalIntegrable (fun x => ∫ y in c..d, dxU x y) volume a b := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab, IntegrableOn]
      simp_rw [intervalIntegral.integral_of_le hcd]
      exact hprod_dx.integral_prod_left
    have hint_Y : IntervalIntegrable (fun x => Complex.I * ∫ y in c..d, dyU x y) volume a b := by
      have h1 : IntervalIntegrable (fun x => ∫ y in c..d, dyU x y) volume a b := by
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab, IntegrableOn]
        simp_rw [intervalIntegral.integral_of_le hcd]
        exact hprod_dy.integral_prod_left
      exact h1.const_mul _
    rw [intervalIntegral.integral_add hint_X hint_Y, intervalIntegral.integral_const_mul, hswap]
    congr 1
    · exact intervalIntegral.integral_congr fun y hy => by rw [Set.uIcc_of_le hcd] at hy; exact hftc_x y hy
    · congr 1
      exact intervalIntegral.integral_congr fun x hx => by rw [Set.uIcc_of_le hab] at hx; exact hftc_y x hx
  simp_rw [hφ_eq]
  rw [← h2]
  ring

/-- Theorem 2A: For any holomorphic `F` on `[x₁, x₂] × [y₁, y₂]` with continuous derivative,
`∫_{x₁}^{x₂} ∫_{y₁}^{y₂} F(x + iy) ∂_{z̄} φ(x + iy) dy dx = 0`. -/
theorem rect_dbar_holomorphic_zero {x₁ x₂ y₁ y₂ : ℝ} (hx : x₁ ≤ x₂) (hy : y₁ ≤ y₂)
    {F : ℂ → ℂ}
    (hF_diff : ∀ x ∈ Set.Icc x₁ x₂, ∀ y ∈ Set.Icc y₁ y₂,
      DifferentiableAt ℂ F ((x : ℂ) + (y : ℂ) * Complex.I))
    (hF_cont : ContinuousOn (fun p : ℝ × ℝ => F ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I))
      (Set.Icc x₁ x₂ ×ˢ Set.Icc y₁ y₂))
    (hF'_cont : ContinuousOn (fun p : ℝ × ℝ => deriv F ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I))
      (Set.Icc x₁ x₂ ×ˢ Set.Icc y₁ y₂)) :
    (∫ x in x₁..x₂, ∫ y in y₁..y₂,
        F ((x : ℂ) + (y : ℂ) * Complex.I) * dbarBump2D x₁ x₂ y₁ y₂ ((x : ℂ) + (y : ℂ) * Complex.I)) = 0 := by
  rw [rect_dbar_subrect_boundary hx hy hF_diff hF_cont hF'_cont]
  have hzero1 : ∀ y : ℝ,
      F ((x₂ : ℂ) + (y : ℂ) * Complex.I) * (bump2D x₁ x₂ y₁ y₂ ((x₂ : ℂ) + (y : ℂ) * Complex.I) : ℂ) -
      F ((x₁ : ℂ) + (y : ℂ) * Complex.I) * (bump2D x₁ x₂ y₁ y₂ ((x₁ : ℂ) + (y : ℂ) * Complex.I) : ℂ) = 0 := by
    intro y; simp [bump2D, bump1D_left, bump1D_right]
  have hzero2 : ∀ x : ℝ,
      F ((x : ℂ) + (y₂ : ℂ) * Complex.I) * (bump2D x₁ x₂ y₁ y₂ ((x : ℂ) + (y₂ : ℂ) * Complex.I) : ℂ) -
      F ((x : ℂ) + (y₁ : ℂ) * Complex.I) * (bump2D x₁ x₂ y₁ y₂ ((x : ℂ) + (y₁ : ℂ) * Complex.I) : ℂ) = 0 := by
    intro x; simp [bump2D, bump1D_left, bump1D_right]
  simp [hzero1, hzero2]

/-- Elementary `arctan` boundary integral for the square `Q_ε`:
`∫_{-ε}^{ε} (2 ε) / (ε² + t²) dt = π`. -/
lemma integral_square_side_eq_pi {ε : ℝ} (hε : 0 < ε) :
    (∫ t in (-ε)..ε, (2 * ε) / (ε ^ 2 + t ^ 2)) = Real.pi := by
  have hderiv : ∀ t ∈ Set.uIcc (-ε) ε,
      HasDerivAt (fun s : ℝ => 2 * Real.arctan (s / ε)) ((2 * ε) / (ε ^ 2 + t ^ 2)) t := by
    intro t _
    have h1 : HasDerivAt (fun s : ℝ => s / ε) (1 / ε) t := (hasDerivAt_id t).div_const ε
    have h2 : HasDerivAt (fun s : ℝ => Real.arctan (s / ε)) ((1 + (t / ε) ^ 2)⁻¹ * (1 / ε)) t :=
      by simpa [Function.comp_def] using (Real.hasDerivAt_arctan (t / ε)).comp t h1
    refine (h2.const_mul 2).congr_deriv ?_
    have hε0 : ε ≠ 0 := ne_of_gt hε
    have hden : ε ^ 2 + t ^ 2 ≠ 0 := by positivity
    field_simp
  have hcont : Continuous (fun t : ℝ => (2 * ε) / (ε ^ 2 + t ^ 2)) := by
    refine continuous_const.div (continuous_const.add (continuous_id.pow 2)) fun t => by positivity
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable _ _)]
  have h1 : ε / ε = 1 := div_self (ne_of_gt hε)
  have h2 : (-ε) / ε = -1 := by rw [neg_div, h1]
  rw [h1, h2, Real.arctan_neg, Real.arctan_one]
  ring

#print axioms rect_dbar_subrect_boundary
#print axioms rect_dbar_holomorphic_zero
#print axioms integral_square_side_eq_pi

/-- Closed rectangle in `ℂ`: `[x₁, x₂] × [y₁, y₂]`. -/
def rectSet (x₁ x₂ y₁ y₂ : ℝ) : Set ℂ :=
  {z : ℂ | z.re ∈ Set.Icc x₁ x₂ ∧ z.im ∈ Set.Icc y₁ y₂}

/-- Open rectangle in `ℂ`: `(x₁, x₂) × (y₁, y₂)`. -/
def openRectSet (x₁ x₂ y₁ y₂ : ℝ) : Set ℂ :=
  {z : ℂ | z.re ∈ Set.Ioo x₁ x₂ ∧ z.im ∈ Set.Ioo y₁ y₂}

lemma measurableSet_rectSet (x₁ x₂ y₁ y₂ : ℝ) : MeasurableSet (rectSet x₁ x₂ y₁ y₂) :=
  (measurableSet_Icc.preimage Complex.measurable_re).inter
    (measurableSet_Icc.preimage Complex.measurable_im)

lemma measurableSet_openRectSet (x₁ x₂ y₁ y₂ : ℝ) : MeasurableSet (openRectSet x₁ x₂ y₁ y₂) :=
  (measurableSet_Ioo.preimage Complex.measurable_re).inter
    (measurableSet_Ioo.preimage Complex.measurable_im)

lemma isOpen_openRectSet (x₁ x₂ y₁ y₂ : ℝ) : IsOpen (openRectSet x₁ x₂ y₁ y₂) :=
  (isOpen_Ioo.preimage Complex.continuous_re).inter
    (isOpen_Ioo.preimage Complex.continuous_im)

lemma isCompact_rectSet (x₁ x₂ y₁ y₂ : ℝ) : IsCompact (rectSet x₁ x₂ y₁ y₂) := by
  have heq : rectSet x₁ x₂ y₁ y₂ = Complex.equivRealProdCLM.toHomeomorph ⁻¹'
      (Set.Icc x₁ x₂ ×ˢ Set.Icc y₁ y₂) := by
    ext z; simp [rectSet]; tauto
  rw [heq]
  exact Complex.equivRealProdCLM.toHomeomorph.isCompact_preimage.mpr
    (isCompact_Icc.prod isCompact_Icc)

/-- Rewrite a 2D planar integral over `rectSet a b c d` as an iterated interval integral. -/
lemma integral_rect_eq_iterated {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    {g : ℂ → ℂ} (hg : IntegrableOn g (rectSet a b c d) (volume : Measure ℂ)) :
    (∫ z in rectSet a b c d, g z ∂(volume : Measure ℂ)) =
      ∫ x in a..b, ∫ y in c..d, g ((x : ℂ) + (y : ℂ) * Complex.I) := by
  have hmp := Complex.volume_preserving_equiv_real_prod
  let S : Set (ℝ × ℝ) := Set.Icc a b ×ˢ Set.Icc c d
  have hpre : Complex.measurableEquivRealProd ⁻¹' S = rectSet a b c d := by
    ext z; simp [S, rectSet]; tauto
  have hrmap : Measure.map Complex.measurableEquivRealProd
      ((volume : Measure ℂ).restrict (rectSet a b c d)) =
      (volume.prod volume).restrict S := by
    rw [← hpre, ← Measure.restrict_map Complex.measurableEquivRealProd.measurable
      (measurableSet_Icc.prod measurableSet_Icc), hmp.map_eq]
    rfl
  have hsymm : ∀ p : ℝ × ℝ, Complex.measurableEquivRealProd.symm p = (p.1 : ℂ) + (p.2 : ℂ) * Complex.I := by
    intro p; apply Complex.ext <;> simp
  have hcomp : ∀ z : ℂ, g (Complex.measurableEquivRealProd.symm (Complex.measurableEquivRealProd z)) = g z := by
    intro z; simp
  have hg_prod : Integrable (fun p : ℝ × ℝ => g ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I))
      ((volume.prod volume).restrict S) := by
    rw [← hrmap]
    have h1 : Integrable (g ∘ Complex.measurableEquivRealProd.symm)
        (Measure.map Complex.measurableEquivRealProd ((volume : Measure ℂ).restrict (rectSet a b c d))) := by
      have hmeas_symm := Complex.measurableEquivRealProd.symm.measurable
      have heq_m : Measure.map Complex.measurableEquivRealProd.symm
          (Measure.map Complex.measurableEquivRealProd ((volume : Measure ℂ).restrict (rectSet a b c d))) =
          (volume : Measure ℂ).restrict (rectSet a b c d) := by
        rw [Measure.map_map hmeas_symm Complex.measurableEquivRealProd.measurable]
        simp
      have haesm : AEStronglyMeasurable (g ∘ Complex.measurableEquivRealProd.symm)
          (Measure.map Complex.measurableEquivRealProd ((volume : Measure ℂ).restrict (rectSet a b c d))) := by
        have hg' : AEStronglyMeasurable g
            (Measure.map Complex.measurableEquivRealProd.symm
              (Measure.map Complex.measurableEquivRealProd ((volume : Measure ℂ).restrict (rectSet a b c d)))) := by
          rw [heq_m]; exact hg.aestronglyMeasurable
        exact hg'.comp_measurable hmeas_symm
      have hcomp_eq : (g ∘ Complex.measurableEquivRealProd.symm) ∘ Complex.measurableEquivRealProd = g := by
        ext z; simp
      exact (integrable_map_measure haesm Complex.measurableEquivRealProd.measurable.aemeasurable).mpr
        (by rw [hcomp_eq]; exact hg)
    simpa [Function.comp_def, hsymm] using h1
  have hint_eq : (∫ z in rectSet a b c d, g z ∂(volume : Measure ℂ)) =
      ∫ p in S, g ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I) ∂(volume.prod volume) := by
    rw [← hrmap, integral_map Complex.measurableEquivRealProd.measurable.aemeasurable
      (by simpa [hrmap] using hg_prod.aestronglyMeasurable)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    have : ((z.re : ℂ) + (z.im : ℂ) * Complex.I) = z := Complex.re_add_im z
    simp [this]
  rw [hint_eq]
  have hS_ae : (volume.prod volume).restrict S =
      (volume.restrict (Set.Ioc a b)).prod (volume.restrict (Set.Ioc c d)) := by
    rw [Measure.prod_restrict]
    refine Measure.restrict_congr_set ?_
    rw [MeasureTheory.ae_eq_set]
    refine ⟨?_, ?_⟩
    · have hsub : S \ (Set.Ioc a b ×ˢ Set.Ioc c d) ⊆ ({a} ×ˢ Set.Icc c d) ∪ (Set.Icc a b ×ˢ {c}) := by
        rintro p ⟨⟨⟨ha1, hb1⟩, ⟨hc1, hd1⟩⟩, hnot⟩
        by_cases ha : p.1 = a
        · exact Or.inl ⟨ha, hc1, hd1⟩
        · refine Or.inr ⟨⟨ha1, hb1⟩, ?_⟩
          by_contra hc
          exact hnot ⟨⟨lt_of_le_of_ne ha1 (Ne.symm ha), hb1⟩, ⟨lt_of_le_of_ne hc1 (Ne.symm hc), hd1⟩⟩
      refine measure_mono_null hsub (measure_union_null ?_ ?_)
      · rw [Measure.prod_prod, Real.volume_singleton, zero_mul]
      · rw [Measure.prod_prod, Real.volume_singleton, mul_zero]
    · have hemp : (Set.Ioc a b ×ˢ Set.Ioc c d) \ S = ∅ :=
        Set.sdiff_eq_empty.mpr (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
      rw [hemp, measure_empty]
  rw [hS_ae, MeasureTheory.integral_prod _ (by rwa [← hS_ae])]
  simp_rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hcd]

/-- Theorem 2B: For `w ∉ rectSet x₁ x₂ y₁ y₂`,
`∫_{x₁}^{x₂} ∫_{y₁}^{y₂} (z - w)⁻¹ * ∂_{z̄} φ(z) dy dx = 0`. -/
theorem rect_pompeiu_outside_zero {x₁ x₂ y₁ y₂ : ℝ} (hx : x₁ ≤ x₂) (hy : y₁ ≤ y₂)
    {w : ℂ} (hw : w ∉ rectSet x₁ x₂ y₁ y₂) :
    (∫ x in x₁..x₂, ∫ y in y₁..y₂,
        (((x : ℂ) + (y : ℂ) * Complex.I) - w)⁻¹ *
          dbarBump2D x₁ x₂ y₁ y₂ ((x : ℂ) + (y : ℂ) * Complex.I)) = 0 := by
  have hne : ∀ x ∈ Set.Icc x₁ x₂, ∀ y ∈ Set.Icc y₁ y₂,
      ((x : ℂ) + (y : ℂ) * Complex.I) - w ≠ 0 := by
    intro x hx' y hy' h0
    apply hw
    have heq : w = (x : ℂ) + (y : ℂ) * Complex.I := (sub_eq_zero.mp h0).symm
    rw [heq]
    exact ⟨by simpa using hx', by simpa using hy'⟩
  refine rect_dbar_holomorphic_zero hx hy (F := fun z => (z - w)⁻¹) ?_ ?_ ?_
  · intro x hx' y hy'
    exact ((differentiableAt_id.sub_const w).inv (hne x hx' y hy'))
  · refine ContinuousOn.inv₀ ?_ (fun p hp => hne p.1 hp.1 p.2 hp.2)
    fun_prop
  · have hderiv_eq : ∀ p ∈ Set.Icc x₁ x₂ ×ˢ Set.Icc y₁ y₂,
        deriv (fun z : ℂ => (z - w)⁻¹) ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I) =
          -((((p.1 : ℂ) + (p.2 : ℂ) * Complex.I) - w) ^ 2)⁻¹ := by
      intro p hp
      have h2 : HasDerivAt (fun z : ℂ => (z - w)⁻¹)
          (-1 / (((p.1 : ℂ) + (p.2 : ℂ) * Complex.I) - w) ^ 2) ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I) :=
        ((hasDerivAt_id' ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I)).sub_const w).inv (hne p.1 hp.1 p.2 hp.2)
      rw [h2.deriv]; ring
    refine ContinuousOn.congr ?_ hderiv_eq
    refine ContinuousOn.neg (ContinuousOn.inv₀ ?_ ?_)
    · fun_prop
    · intro p hp; exact pow_ne_zero 2 (hne p.1 hp.1 p.2 hp.2)

/-- Local integrability of `z ↦ (z - w)⁻¹ * dbarBump2D z` on any closed rectangle `rectSet a b c d`. -/
lemma integrableOn_inv_sub_mul_dbar (x₁ x₂ y₁ y₂ a b c d : ℝ) (w : ℂ) :
    IntegrableOn (fun z : ℂ => (z - w)⁻¹ * dbarBump2D x₁ x₂ y₁ y₂ z)
      (rectSet a b c d) (volume : Measure ℂ) := by
  have hcomp := isCompact_rectSet a b c d
  have hcont_dbar : Continuous (dbarBump2D x₁ x₂ y₁ y₂) := by
    unfold dbarBump2D bump1D bump1D'; fun_prop
  obtain ⟨M, hM⟩ := hcomp.exists_bound_of_continuousOn hcont_dbar.continuousOn
  obtain ⟨R, hR⟩ := hcomp.isBounded.subset_ball w
  have hR_pos : 0 < max R 1 := by positivity
  have hsub : rectSet a b c d ⊆ Metric.ball w (max R 1) :=
    Set.Subset.trans hR (Metric.ball_subset_ball (le_max_left R 1))
  have hmeas : AEStronglyMeasurable (fun z : ℂ => (z - w)⁻¹ * dbarBump2D x₁ x₂ y₁ y₂ z)
      ((volume : Measure ℂ).restrict (rectSet a b c d)) := by
    refine Measurable.aestronglyMeasurable ?_
    exact ((measurable_id.sub measurable_const).inv).mul hcont_dbar.measurable
  refine ⟨hmeas, ?_⟩
  have hfin : ∫⁻ z in rectSet a b c d, ‖(z - w)⁻¹ * dbarBump2D x₁ x₂ y₁ y₂ z‖ₑ ∂(volume : Measure ℂ) ≤
      ENNReal.ofReal (max M 0) * ENNReal.ofReal (16 * max R 1) := by
    calc ∫⁻ z in rectSet a b c d, ‖(z - w)⁻¹ * dbarBump2D x₁ x₂ y₁ y₂ z‖ₑ ∂(volume : Measure ℂ)
        ≤ ∫⁻ z in rectSet a b c d, ENNReal.ofReal (max M 0) * ENNReal.ofReal ‖z - w‖⁻¹
            ∂(volume : Measure ℂ) := by
          refine setLIntegral_mono' (measurableSet_rectSet a b c d) fun z hz => ?_
          rw [← ofReal_norm, norm_mul, norm_inv]
          rw [← ENNReal.ofReal_mul (le_max_right M 0)]
          apply ENNReal.ofReal_le_ofReal
          have hMz : ‖dbarBump2D x₁ x₂ y₁ y₂ z‖ ≤ max M 0 := le_trans (hM z hz) (le_max_left M 0)
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_right hMz (inv_nonneg.mpr (norm_nonneg _))
      _ = ENNReal.ofReal (max M 0) *
            ∫⁻ z in rectSet a b c d, ENNReal.ofReal ‖z - w‖⁻¹ ∂(volume : Measure ℂ) :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal (max M 0) *
            ∫⁻ z in Metric.ball w (max R 1), ENNReal.ofReal ‖z - w‖⁻¹ ∂(volume : Measure ℂ) :=
          mul_le_mul_of_nonneg_left (lintegral_mono_set hsub) zero_le
      _ ≤ ENNReal.ofReal (max M 0) * ENNReal.ofReal (16 * max R 1) :=
          mul_le_mul_of_nonneg_left (ball_inv_norm_lintegral_le w hR_pos) zero_le
  exact lt_of_le_of_lt hfin (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)

#print axioms integral_rect_eq_iterated
#print axioms rect_pompeiu_outside_zero
#print axioms integrableOn_inv_sub_mul_dbar


/-- Splitting a planar integral over `rectSet a b c d` vertically at `m ∈ [a, b]`. -/
lemma setIntegral_rectSet_split_x {a m b c d : ℝ} (ham : a ≤ m) (hmb : m ≤ b)
    {g : ℂ → ℂ} (hg : IntegrableOn g (rectSet a b c d) (volume : Measure ℂ)) :
    (∫ z in rectSet a b c d, g z ∂(volume : Measure ℂ)) =
      (∫ z in rectSet a m c d, g z ∂(volume : Measure ℂ)) +
      (∫ z in rectSet m b c d, g z ∂(volume : Measure ℂ)) := by
  have hunion : rectSet a b c d = rectSet a m c d ∪ rectSet m b c d := by
    ext z; simp only [rectSet, Set.mem_union, Set.mem_Icc]
    constructor
    · rintro ⟨⟨ha, hb⟩, hc, hd⟩
      rcases le_total z.re m with h | h
      · exact Or.inl ⟨⟨ha, h⟩, hc, hd⟩
      · exact Or.inr ⟨⟨h, hb⟩, hc, hd⟩
    · rintro (⟨⟨ha, hm⟩, hc, hd⟩ | ⟨⟨hm, hb⟩, hc, hd⟩)
      · exact ⟨⟨ha, le_trans hm hmb⟩, hc, hd⟩
      · exact ⟨⟨le_trans ham hm, hb⟩, hc, hd⟩
  have hsub1 : rectSet a m c d ⊆ rectSet a b c d := by
    rw [hunion]; exact Set.subset_union_left
  have hsub2 : rectSet m b c d ⊆ rectSet a b c d := by
    rw [hunion]; exact Set.subset_union_right
  have hinter : (volume : Measure ℂ) (rectSet a m c d ∩ rectSet m b c d) = 0 := by
    have hsub : rectSet a m c d ∩ rectSet m b c d ⊆
        Complex.measurableEquivRealProd ⁻¹' ({m} ×ˢ Set.Icc c d) := by
      rintro z ⟨⟨⟨_, hm1⟩, hc, hd⟩, ⟨⟨hm2, _⟩, _, _⟩⟩
      exact ⟨le_antisymm hm1 hm2, hc, hd⟩
    refine measure_mono_null hsub ?_
    have hmp := Complex.volume_preserving_equiv_real_prod
    rw [hmp.measure_preimage (MeasurableSet.nullMeasurableSet (measurableSet_singleton m |>.prod measurableSet_Icc))]
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, zero_mul]
  have hunion' : rectSet a b c d = rectSet a m c d ∪ (rectSet m b c d \ rectSet a m c d) := by
    rw [hunion, Set.union_sdiff_self]
  have hae : (rectSet m b c d \ rectSet a m c d : Set ℂ) =ᵐ[volume] rectSet m b c d := by
    rw [MeasureTheory.ae_eq_set]
    refine ⟨by rw [Set.sdiff_eq_empty.mpr Set.sdiff_subset, measure_empty], ?_⟩
    have hsub' : rectSet m b c d \ (rectSet m b c d \ rectSet a m c d) ⊆
        rectSet a m c d ∩ rectSet m b c d := by
      rintro z ⟨hz2, hnot⟩
      exact ⟨by by_contra hz1; exact hnot ⟨hz2, hz1⟩, hz2⟩
    exact measure_mono_null hsub' hinter
  rw [hunion', setIntegral_union disjoint_sdiff_self_right
    ((measurableSet_rectSet m b c d).diff (measurableSet_rectSet a m c d))
    (hg.mono_set hsub1) ((hg.mono_set hsub2).mono_set Set.sdiff_subset)]
  rw [setIntegral_congr_set hae]

/-- Splitting a planar integral over `rectSet a b c d` horizontally at `m ∈ [c, d]`. -/
lemma setIntegral_rectSet_split_y {a b c m d : ℝ} (hcm : c ≤ m) (hmd : m ≤ d)
    {g : ℂ → ℂ} (hg : IntegrableOn g (rectSet a b c d) (volume : Measure ℂ)) :
    (∫ z in rectSet a b c d, g z ∂(volume : Measure ℂ)) =
      (∫ z in rectSet a b c m, g z ∂(volume : Measure ℂ)) +
      (∫ z in rectSet a b m d, g z ∂(volume : Measure ℂ)) := by
  have hunion : rectSet a b c d = rectSet a b c m ∪ rectSet a b m d := by
    ext z; simp only [rectSet, Set.mem_union, Set.mem_Icc]
    constructor
    · rintro ⟨⟨ha, hb⟩, hc, hd⟩
      rcases le_total z.im m with h | h
      · exact Or.inl ⟨⟨ha, hb⟩, hc, h⟩
      · exact Or.inr ⟨⟨ha, hb⟩, h, hd⟩
    · rintro (⟨⟨ha, hb⟩, hc, hm⟩ | ⟨⟨ha, hb⟩, hm, hd⟩)
      · exact ⟨⟨ha, hb⟩, hc, le_trans hm hmd⟩
      · exact ⟨⟨ha, hb⟩, le_trans hcm hm, hd⟩
  have hsub1 : rectSet a b c m ⊆ rectSet a b c d := by
    rw [hunion]; exact Set.subset_union_left
  have hsub2 : rectSet a b m d ⊆ rectSet a b c d := by
    rw [hunion]; exact Set.subset_union_right
  have hinter : (volume : Measure ℂ) (rectSet a b c m ∩ rectSet a b m d) = 0 := by
    have hsub : rectSet a b c m ∩ rectSet a b m d ⊆
        Complex.measurableEquivRealProd ⁻¹' (Set.Icc a b ×ˢ {m}) := by
      rintro z ⟨⟨⟨ha, hb⟩, _, hm1⟩, ⟨_, hm2, _⟩⟩
      exact ⟨⟨ha, hb⟩, le_antisymm hm1 hm2⟩
    refine measure_mono_null hsub ?_
    have hmp := Complex.volume_preserving_equiv_real_prod
    rw [hmp.measure_preimage (MeasurableSet.nullMeasurableSet (measurableSet_Icc.prod (measurableSet_singleton m)))]
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, mul_zero]
  have hunion' : rectSet a b c d = rectSet a b c m ∪ (rectSet a b m d \ rectSet a b c m) := by
    rw [hunion, Set.union_sdiff_self]
  have hae : (rectSet a b m d \ rectSet a b c m : Set ℂ) =ᵐ[volume] rectSet a b m d := by
    rw [MeasureTheory.ae_eq_set]
    refine ⟨by rw [Set.sdiff_eq_empty.mpr Set.sdiff_subset, measure_empty], ?_⟩
    have hsub' : rectSet a b m d \ (rectSet a b m d \ rectSet a b c m) ⊆
        rectSet a b c m ∩ rectSet a b m d := by
      rintro z ⟨hz2, hnot⟩
      exact ⟨by by_contra hz1; exact hnot ⟨hz2, hz1⟩, hz2⟩
    exact measure_mono_null hsub' hinter
  rw [hunion', setIntegral_union disjoint_sdiff_self_right
    ((measurableSet_rectSet a b m d).diff (measurableSet_rectSet a b c m))
    (hg.mono_set hsub1) ((hg.mono_set hsub2).mono_set Set.sdiff_subset)]
  rw [setIntegral_congr_set hae]

/-- Apply `rect_dbar_subrect_boundary` to `F(z) = (z - w)⁻¹` on any subrectangle `rectSet a b c d`
that does not contain `w`. -/
lemma rect_pompeiu_inv_sub_boundary {x₁ x₂ y₁ y₂ a b c d : ℝ}
    (hab : a ≤ b) (hcd : c ≤ d) {w : ℂ} (hw : w ∉ rectSet a b c d) :
    (∫ z in rectSet a b c d, (z - w)⁻¹ * dbarBump2D x₁ x₂ y₁ y₂ z ∂(volume : Measure ℂ)) =
      ((∫ y in c..d,
          ((((b : ℂ) + (y : ℂ) * Complex.I) - w)⁻¹ *
              (bump2D x₁ x₂ y₁ y₂ ((b : ℂ) + (y : ℂ) * Complex.I) : ℂ) -
           (((a : ℂ) + (y : ℂ) * Complex.I) - w)⁻¹ *
              (bump2D x₁ x₂ y₁ y₂ ((a : ℂ) + (y : ℂ) * Complex.I) : ℂ))) +
       Complex.I * (∫ x in a..b,
          ((((x : ℂ) + (d : ℂ) * Complex.I) - w)⁻¹ *
              (bump2D x₁ x₂ y₁ y₂ ((x : ℂ) + (d : ℂ) * Complex.I) : ℂ) -
           (((x : ℂ) + (c : ℂ) * Complex.I) - w)⁻¹ *
              (bump2D x₁ x₂ y₁ y₂ ((x : ℂ) + (c : ℂ) * Complex.I) : ℂ)))) / 2 := by
  rw [integral_rect_eq_iterated hab hcd (integrableOn_inv_sub_mul_dbar x₁ x₂ y₁ y₂ a b c d w)]
  have hne : ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc c d,
      ((x : ℂ) + (y : ℂ) * Complex.I) - w ≠ 0 := by
    intro x hx' y hy' h0
    apply hw
    have heq : w = (x : ℂ) + (y : ℂ) * Complex.I := (sub_eq_zero.mp h0).symm
    rw [heq]; exact ⟨by simpa using hx', by simpa using hy'⟩
  refine rect_dbar_subrect_boundary hab hcd (F := fun z => (z - w)⁻¹) ?_ ?_ ?_
  · intro x hx' y hy'; exact (differentiableAt_id.sub_const w).inv (hne x hx' y hy')
  · refine ContinuousOn.inv₀ ?_ (fun p hp => hne p.1 hp.1 p.2 hp.2); fun_prop
  · have hderiv_eq : ∀ p ∈ Set.Icc a b ×ˢ Set.Icc c d,
        deriv (fun z : ℂ => (z - w)⁻¹) ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I) =
          -((((p.1 : ℂ) + (p.2 : ℂ) * Complex.I) - w) ^ 2)⁻¹ := by
      intro p hp
      have h2 : HasDerivAt (fun z : ℂ => (z - w)⁻¹)
          (-1 / (((p.1 : ℂ) + (p.2 : ℂ) * Complex.I) - w) ^ 2) ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I) :=
        ((hasDerivAt_id' ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I)).sub_const w).inv (hne p.1 hp.1 p.2 hp.2)
      rw [h2.deriv]; ring
    refine ContinuousOn.congr ?_ hderiv_eq
    refine ContinuousOn.neg (ContinuousOn.inv₀ ?_ fun p hp => pow_ne_zero 2 (hne p.1 hp.1 p.2 hp.2))
    fun_prop

set_option maxHeartbeats 600000 in
/-- Theorem 2C (Rectangular Cauchy–Pompeiu Fundamental Formula):
For every interior point `w ∈ openRectSet x₁ x₂ y₁ y₂`,
`∫ z in rectSet x₁ x₂ y₁ y₂, (z - w)⁻¹ * ∂_{z̄} φ(z) dz = -π * φ(w)`. -/
theorem rect_pompeiu_inside_eq {x₁ x₂ y₁ y₂ : ℝ} {w : ℂ}
    (hw : w ∈ openRectSet x₁ x₂ y₁ y₂) :
    (∫ z in rectSet x₁ x₂ y₁ y₂,
        (z - w)⁻¹ * dbarBump2D x₁ x₂ y₁ y₂ z ∂(volume : Measure ℂ)) =
      -((Real.pi : ℂ) * (bump2D x₁ x₂ y₁ y₂ w : ℂ)) := by
  set u := w.re
  set v := w.im
  have hx1u : x₁ < u := hw.1.1
  have hux2 : u < x₂ := hw.1.2
  have hy1v : y₁ < v := hw.2.1
  have hvy2 : v < y₂ := hw.2.2
  have hw_eq : w = (u : ℂ) + (v : ℂ) * Complex.I := (Complex.re_add_im w).symm
  let g : ℂ → ℂ := fun z => (z - w)⁻¹ * dbarBump2D x₁ x₂ y₁ y₂ z
  let φ : ℂ → ℂ := fun z => (bump2D x₁ x₂ y₁ y₂ z : ℂ)
  have hg_int : IntegrableOn g (rectSet x₁ x₂ y₁ y₂) (volume : Measure ℂ) :=
    integrableOn_inv_sub_mul_dbar x₁ x₂ y₁ y₂ x₁ x₂ y₁ y₂ w
  have hcont_dbar : Continuous (dbarBump2D x₁ x₂ y₁ y₂) := by
    unfold dbarBump2D bump1D bump1D'; fun_prop
  obtain ⟨M0, hM0⟩ := (isCompact_rectSet x₁ x₂ y₁ y₂).exists_bound_of_continuousOn hcont_dbar.continuousOn
  set M := max M0 0 + 1 with hM_def
  have hM_pos : 0 < M := by positivity
  have hM_bound : ∀ z ∈ rectSet x₁ x₂ y₁ y₂, ‖dbarBump2D x₁ x₂ y₁ y₂ z‖ ≤ M := by
    intro z hz; linarith [hM0 z hz, le_max_left M0 0]
  have hcont_φ : Continuous φ := by
    dsimp only [φ]; unfold bump2D bump1D; fun_prop
  -- Show the norm of the difference is `< η` for every `η > 0`.
  suffices hnorm : ‖(∫ z in rectSet x₁ x₂ y₁ y₂, g z ∂(volume : Measure ℂ)) -
      (-((Real.pi : ℂ) * φ w))‖ = 0 by
    exact sub_eq_zero.mp (norm_eq_zero.mp hnorm)
  apply le_antisymm _ (norm_nonneg _)
  apply le_of_forall_pos_le_add
  intro η hη
  rw [zero_add]
  -- Continuity of `φ` at `w` gives `δ > 0` with `‖φ z - φ w‖ ≤ η / 16` for `‖z - w‖ < δ`.
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp (hcont_φ.continuousAt (x := w)) (η / 16) (by positivity)
  set ε := min (min (min (u - x₁) (x₂ - u)) (min (v - y₁) (y₂ - v)))
               (min (δ / 3) (η / (64 * M))) / 2 with hε_def
  have hε_pos : 0 < ε := by
    have h1 : 0 < u - x₁ := sub_pos.mpr hx1u
    have h2 : 0 < x₂ - u := sub_pos.mpr hux2
    have h3 : 0 < v - y₁ := sub_pos.mpr hy1v
    have h4 : 0 < y₂ - v := sub_pos.mpr hvy2
    have h5 : 0 < δ / 3 := by positivity
    have h6 : 0 < η / (64 * M) := by positivity
    positivity
  have hε_ux1 : x₁ ≤ u - ε := by
    have : ε ≤ (u - x₁) / 2 := by
      have hle : min (min (min (u - x₁) (x₂ - u)) (min (v - y₁) (y₂ - v)))
                     (min (δ / 3) (η / (64 * M))) ≤ u - x₁ :=
        le_trans (min_le_left _ _) (le_trans (min_le_left _ _) (min_le_left _ _))
      linarith
    linarith
  have hε_ux2 : u + ε ≤ x₂ := by
    have : ε ≤ (x₂ - u) / 2 := by
      have hle : min (min (min (u - x₁) (x₂ - u)) (min (v - y₁) (y₂ - v)))
                     (min (δ / 3) (η / (64 * M))) ≤ x₂ - u :=
        le_trans (min_le_left _ _) (le_trans (min_le_left _ _) (min_le_right _ _))
      linarith
    linarith
  have hε_vy1 : y₁ ≤ v - ε := by
    have : ε ≤ (v - y₁) / 2 := by
      have hle : min (min (min (u - x₁) (x₂ - u)) (min (v - y₁) (y₂ - v)))
                     (min (δ / 3) (η / (64 * M))) ≤ v - y₁ :=
        le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
      linarith
    linarith
  have hε_vy2 : v + ε ≤ y₂ := by
    have : ε ≤ (y₂ - v) / 2 := by
      have hle : min (min (min (u - x₁) (x₂ - u)) (min (v - y₁) (y₂ - v)))
                     (min (δ / 3) (η / (64 * M))) ≤ y₂ - v :=
        le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (min_le_right _ _))
      linarith
    linarith
  have hε_δ : 2 * ε < δ := by
    have hle : min (min (min (u - x₁) (x₂ - u)) (min (v - y₁) (y₂ - v)))
                   (min (δ / 3) (η / (64 * M))) ≤ δ / 3 :=
      le_trans (min_le_right _ _) (min_le_left _ _)
    linarith
  have hε_M : 32 * M * ε ≤ η / 4 := by
    have hle : min (min (min (u - x₁) (x₂ - u)) (min (v - y₁) (y₂ - v)))
                   (min (δ / 3) (η / (64 * M))) ≤ η / (64 * M) :=
      le_trans (min_le_right _ _) (min_le_right _ _)
    have hε_le : ε ≤ η / (128 * M) := by rw [show η / (128 * M) = (η / (64 * M)) / 2 by ring]; linarith
    calc 32 * M * ε ≤ 32 * M * (η / (128 * M)) := by nlinarith
      _ = η / 4 := by field_simp; ring
  -- Step 1: Decompose `∫_{R} g` into `R_L, R_R, R_B, R_T, Q_ε`.
  have hsplit : (∫ z in rectSet x₁ x₂ y₁ y₂, g z ∂(volume : Measure ℂ)) =
      (∫ z in rectSet x₁ (u - ε) y₁ y₂, g z ∂(volume : Measure ℂ)) +
      (∫ z in rectSet (u + ε) x₂ y₁ y₂, g z ∂(volume : Measure ℂ)) +
      (∫ z in rectSet (u - ε) (u + ε) y₁ (v - ε), g z ∂(volume : Measure ℂ)) +
      (∫ z in rectSet (u - ε) (u + ε) (v + ε) y₂, g z ∂(volume : Measure ℂ)) +
      (∫ z in rectSet (u - ε) (u + ε) (v - ε) (v + ε), g z ∂(volume : Measure ℂ)) := by
    have h1 := setIntegral_rectSet_split_x hε_ux1 (by linarith) hg_int
    have h2 := setIntegral_rectSet_split_x (a := u - ε) (m := u + ε) (b := x₂)
      (by linarith) hε_ux2 (hg_int.mono_set (by
        intro z hz; exact ⟨⟨le_trans hε_ux1 hz.1.1, hz.1.2⟩, hz.2⟩))
    have hmid_int : IntegrableOn g (rectSet (u - ε) (u + ε) y₁ y₂) (volume : Measure ℂ) :=
      hg_int.mono_set (by intro z hz; exact ⟨⟨le_trans hε_ux1 hz.1.1, le_trans hz.1.2 hε_ux2⟩, hz.2⟩)
    have h3 := setIntegral_rectSet_split_y hε_vy1 (by linarith) hmid_int
    have h4 := setIntegral_rectSet_split_y (c := v - ε) (m := v + ε) (d := y₂)
      (by linarith) hε_vy2 (hmid_int.mono_set (by
        intro z hz; exact ⟨hz.1, le_trans hε_vy1 hz.2.1, hz.2.2⟩))
    rw [h1, h2, h3, h4]; ring
  -- Step 2: Apply `rect_pompeiu_inv_sub_boundary` to `R_L, R_R, R_B, R_T`.
  have hw_RL : w ∉ rectSet x₁ (u - ε) y₁ y₂ := by
    intro h; linarith [h.1.2]
  have hw_RR : w ∉ rectSet (u + ε) x₂ y₁ y₂ := by
    intro h; linarith [h.1.1]
  have hw_RB : w ∉ rectSet (u - ε) (u + ε) y₁ (v - ε) := by
    intro h; linarith [h.2.2]
  have hw_RT : w ∉ rectSet (u - ε) (u + ε) (v + ε) y₂ := by
    intro h; linarith [h.2.1]
  have hRL := rect_pompeiu_inv_sub_boundary (x₁ := x₁) (x₂ := x₂) (y₁ := y₁) (y₂ := y₂)
    hε_ux1 (by linarith) hw_RL
  have hRR := rect_pompeiu_inv_sub_boundary (x₁ := x₁) (x₂ := x₂) (y₁ := y₁) (y₂ := y₂)
    hε_ux2 (by linarith) hw_RR
  have hRB := rect_pompeiu_inv_sub_boundary (x₁ := x₁) (x₂ := x₂) (y₁ := y₁) (y₂ := y₂)
    (by linarith) hε_vy1 hw_RB
  have hRT := rect_pompeiu_inv_sub_boundary (x₁ := x₁) (x₂ := x₂) (y₁ := y₁) (y₂ := y₂)
    (by linarith) hε_vy2 hw_RT
  -- Outer boundary terms vanish by `bump1D_left` / `bump1D_right`
  have hφ_x1 : ∀ y : ℝ, φ ((x₁ : ℂ) + (y : ℂ) * Complex.I) = 0 := by
    intro y; simp [φ, bump2D, bump1D_left]
  have hφ_x2 : ∀ y : ℝ, φ ((x₂ : ℂ) + (y : ℂ) * Complex.I) = 0 := by
    intro y; simp [φ, bump2D, bump1D_right]
  have hφ_y1 : ∀ x : ℝ, φ ((x : ℂ) + (y₁ : ℂ) * Complex.I) = 0 := by
    intro x; simp [φ, bump2D, bump1D_left]
  have hφ_y2 : ∀ x : ℝ, φ ((x : ℂ) + (y₂ : ℂ) * Complex.I) = 0 := by
    intro x; simp [φ, bump2D, bump1D_right]
  -- Simplify each of the 4 exterior integrals
  let V : ℝ → ℂ := fun y =>
    ((((u - ε : ℝ) : ℂ) + (y : ℂ) * Complex.I) - w)⁻¹ * φ (((u - ε : ℝ) : ℂ) + (y : ℂ) * Complex.I) -
    ((((u + ε : ℝ) : ℂ) + (y : ℂ) * Complex.I) - w)⁻¹ * φ (((u + ε : ℝ) : ℂ) + (y : ℂ) * Complex.I)
  let H : ℝ → ℂ := fun x =>
    (((x : ℂ) + ((v - ε : ℝ) : ℂ) * Complex.I) - w)⁻¹ * φ ((x : ℂ) + ((v - ε : ℝ) : ℂ) * Complex.I) -
    (((x : ℂ) + ((v + ε : ℝ) : ℂ) * Complex.I) - w)⁻¹ * φ ((x : ℂ) + ((v + ε : ℝ) : ℂ) * Complex.I)
  have hV_cont : Continuous V := by
    dsimp only [V]
    refine Continuous.sub ?_ ?_
    · refine (Continuous.inv₀ ?_ fun y => ?_).mul (hcont_φ.comp (by fun_prop))
      · fun_prop
      · intro h0; have := congr_arg Complex.re h0; simp [u] at this; linarith
    · refine (Continuous.inv₀ ?_ fun y => ?_).mul (hcont_φ.comp (by fun_prop))
      · fun_prop
      · intro h0; have := congr_arg Complex.re h0; simp [u] at this; linarith
  have hH_cont : Continuous H := by
    dsimp only [H]
    refine Continuous.sub ?_ ?_
    · refine (Continuous.inv₀ ?_ fun x => ?_).mul (hcont_φ.comp (by fun_prop))
      · fun_prop
      · intro h0; have := congr_arg Complex.im h0; simp [v] at this; linarith
    · refine (Continuous.inv₀ ?_ fun x => ?_).mul (hcont_φ.comp (by fun_prop))
      · fun_prop
      · intro h0; have := congr_arg Complex.im h0; simp [v] at this; linarith
  have hsum_ext :
      (∫ z in rectSet x₁ (u - ε) y₁ y₂, g z ∂(volume : Measure ℂ)) +
      (∫ z in rectSet (u + ε) x₂ y₁ y₂, g z ∂(volume : Measure ℂ)) +
      (∫ z in rectSet (u - ε) (u + ε) y₁ (v - ε), g z ∂(volume : Measure ℂ)) +
      (∫ z in rectSet (u - ε) (u + ε) (v + ε) y₂, g z ∂(volume : Measure ℂ)) =
        ((∫ y in (v - ε)..(v + ε), V y) + Complex.I * (∫ x in (u - ε)..(u + ε), H x)) / 2 := by
    rw [show (∫ z in rectSet x₁ (u - ε) y₁ y₂, g z ∂(volume : Measure ℂ)) =
          (∫ y in y₁..y₂, ((((u - ε : ℝ) : ℂ) + (y : ℂ) * Complex.I) - w)⁻¹ *
            φ (((u - ε : ℝ) : ℂ) + (y : ℂ) * Complex.I)) / 2 by
          simpa [g, φ, hφ_x1, hφ_y1, hφ_y2] using hRL]
    rw [show (∫ z in rectSet (u + ε) x₂ y₁ y₂, g z ∂(volume : Measure ℂ)) =
          (∫ y in y₁..y₂, -((((u + ε : ℝ) : ℂ) + (y : ℂ) * Complex.I) - w)⁻¹ *
            φ (((u + ε : ℝ) : ℂ) + (y : ℂ) * Complex.I)) / 2 by
          simpa [g, φ, hφ_x2, hφ_y1, hφ_y2] using hRR]
    rw [show (∫ z in rectSet (u - ε) (u + ε) y₁ (v - ε), g z ∂(volume : Measure ℂ)) =
          ((∫ y in y₁..(v - ε), -V y) +
           Complex.I * (∫ x in (u - ε)..(u + ε),
             (((x : ℂ) + ((v - ε : ℝ) : ℂ) * Complex.I) - w)⁻¹ *
               φ ((x : ℂ) + ((v - ε : ℝ) : ℂ) * Complex.I))) / 2 by
          dsimp only [g]; rw [hRB]
          have h1 : ∀ y : ℝ,
              ((((u + ε : ℝ) : ℂ) + (y : ℂ) * Complex.I) - w)⁻¹ *
                (bump2D x₁ x₂ y₁ y₂ (((u + ε : ℝ) : ℂ) + (y : ℂ) * Complex.I) : ℂ) -
              ((((u - ε : ℝ) : ℂ) + (y : ℂ) * Complex.I) - w)⁻¹ *
                (bump2D x₁ x₂ y₁ y₂ (((u - ε : ℝ) : ℂ) + (y : ℂ) * Complex.I) : ℂ) = -V y := by
            intro y; dsimp only [V, φ]; ring
          have h2 : ∀ x : ℝ,
              (((x : ℂ) + ((v - ε : ℝ) : ℂ) * Complex.I) - w)⁻¹ *
                (bump2D x₁ x₂ y₁ y₂ ((x : ℂ) + ((v - ε : ℝ) : ℂ) * Complex.I) : ℂ) -
              (((x : ℂ) + (y₁ : ℂ) * Complex.I) - w)⁻¹ *
                (bump2D x₁ x₂ y₁ y₂ ((x : ℂ) + (y₁ : ℂ) * Complex.I) : ℂ) =
              (((x : ℂ) + ((v - ε : ℝ) : ℂ) * Complex.I) - w)⁻¹ *
                φ ((x : ℂ) + ((v - ε : ℝ) : ℂ) * Complex.I) := by
            intro x; dsimp only [φ]; rw [show (bump2D x₁ x₂ y₁ y₂ ((x : ℂ) + (y₁ : ℂ) * Complex.I) : ℂ) = 0 from hφ_y1 x]; ring
          simp_rw [h1, h2]]
    rw [show (∫ z in rectSet (u - ε) (u + ε) (v + ε) y₂, g z ∂(volume : Measure ℂ)) =
          ((∫ y in (v + ε)..y₂, -V y) +
           Complex.I * (∫ x in (u - ε)..(u + ε),
             -(((x : ℂ) + ((v + ε : ℝ) : ℂ) * Complex.I) - w)⁻¹ *
               φ ((x : ℂ) + ((v + ε : ℝ) : ℂ) * Complex.I))) / 2 by
          dsimp only [g]; rw [hRT]
          have h1 : ∀ y : ℝ,
              ((((u + ε : ℝ) : ℂ) + (y : ℂ) * Complex.I) - w)⁻¹ *
                (bump2D x₁ x₂ y₁ y₂ (((u + ε : ℝ) : ℂ) + (y : ℂ) * Complex.I) : ℂ) -
              ((((u - ε : ℝ) : ℂ) + (y : ℂ) * Complex.I) - w)⁻¹ *
                (bump2D x₁ x₂ y₁ y₂ (((u - ε : ℝ) : ℂ) + (y : ℂ) * Complex.I) : ℂ) = -V y := by
            intro y; dsimp only [V, φ]; ring
          have h2 : ∀ x : ℝ,
              (((x : ℂ) + (y₂ : ℂ) * Complex.I) - w)⁻¹ *
                (bump2D x₁ x₂ y₁ y₂ ((x : ℂ) + (y₂ : ℂ) * Complex.I) : ℂ) -
              (((x : ℂ) + ((v + ε : ℝ) : ℂ) * Complex.I) - w)⁻¹ *
                (bump2D x₁ x₂ y₁ y₂ ((x : ℂ) + ((v + ε : ℝ) : ℂ) * Complex.I) : ℂ) =
              -(((x : ℂ) + ((v + ε : ℝ) : ℂ) * Complex.I) - w)⁻¹ *
                φ ((x : ℂ) + ((v + ε : ℝ) : ℂ) * Complex.I) := by
            intro x; dsimp only [φ]; rw [show (bump2D x₁ x₂ y₁ y₂ ((x : ℂ) + (y₂ : ℂ) * Complex.I) : ℂ) = 0 from hφ_y2 x]; ring
          simp_rw [h1, h2]]
    have hV_add1 : (∫ y in y₁..y₂, ((((u - ε : ℝ) : ℂ) + (y : ℂ) * Complex.I) - w)⁻¹ *
          φ (((u - ε : ℝ) : ℂ) + (y : ℂ) * Complex.I)) +
        (∫ y in y₁..y₂, -((((u + ε : ℝ) : ℂ) + (y : ℂ) * Complex.I) - w)⁻¹ *
          φ (((u + ε : ℝ) : ℂ) + (y : ℂ) * Complex.I)) = ∫ y in y₁..y₂, V y := by
      have hc1 : Continuous (fun y : ℝ => ((((u - ε : ℝ) : ℂ) + (y : ℂ) * Complex.I) - w)⁻¹ *
          φ (((u - ε : ℝ) : ℂ) + (y : ℂ) * Complex.I)) := by
        refine (Continuous.inv₀ ((continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).sub continuous_const) fun y h0 => ?_).mul (hcont_φ.comp (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)))
        have := congr_arg Complex.re h0; simp [u] at this; linarith
      have hc2 : Continuous (fun y : ℝ => -((((u + ε : ℝ) : ℂ) + (y : ℂ) * Complex.I) - w)⁻¹ *
          φ (((u + ε : ℝ) : ℂ) + (y : ℂ) * Complex.I)) := by
        refine ((Continuous.inv₀ ((continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).sub continuous_const) fun y h0 => ?_).neg).mul (hcont_φ.comp (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)))
        have := congr_arg Complex.re h0; simp [u] at this; linarith
      rw [← intervalIntegral.integral_add (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _)]
      exact intervalIntegral.integral_congr fun y _ => by simp [V, sub_eq_add_neg]
    have hV_split : (∫ y in y₁..y₂, V y) =
        (∫ y in y₁..(v - ε), V y) + (∫ y in (v - ε)..(v + ε), V y) + (∫ y in (v + ε)..y₂, V y) := by
      rw [intervalIntegral.integral_add_adjacent_intervals (hV_cont.intervalIntegrable _ _) (hV_cont.intervalIntegrable _ _),
          intervalIntegral.integral_add_adjacent_intervals (hV_cont.intervalIntegrable _ _) (hV_cont.intervalIntegrable _ _)]
    have hH_comb :
        (∫ x in (u - ε)..(u + ε), (((x : ℂ) + ((v - ε : ℝ) : ℂ) * Complex.I) - w)⁻¹ *
          φ ((x : ℂ) + ((v - ε : ℝ) : ℂ) * Complex.I)) +
        (∫ x in (u - ε)..(u + ε), -(((x : ℂ) + ((v + ε : ℝ) : ℂ) * Complex.I) - w)⁻¹ *
          φ ((x : ℂ) + ((v + ε : ℝ) : ℂ) * Complex.I)) =
        ∫ x in (u - ε)..(u + ε), H x := by
      have hc1 : Continuous (fun x : ℝ => (((x : ℂ) + ((v - ε : ℝ) : ℂ) * Complex.I) - w)⁻¹ *
          φ ((x : ℂ) + ((v - ε : ℝ) : ℂ) * Complex.I)) := by
        refine (Continuous.inv₀ ((Complex.continuous_ofReal.add continuous_const).sub continuous_const) fun x h0 => ?_).mul (hcont_φ.comp (Complex.continuous_ofReal.add continuous_const))
        have := congr_arg Complex.im h0; simp [v] at this; linarith
      have hc2 : Continuous (fun x : ℝ => -(((x : ℂ) + ((v + ε : ℝ) : ℂ) * Complex.I) - w)⁻¹ *
          φ ((x : ℂ) + ((v + ε : ℝ) : ℂ) * Complex.I)) := by
        refine ((Continuous.inv₀ ((Complex.continuous_ofReal.add continuous_const).sub continuous_const) fun x h0 => ?_).neg).mul (hcont_φ.comp (Complex.continuous_ofReal.add continuous_const))
        have := congr_arg Complex.im h0; simp [v] at this; linarith
      rw [← intervalIntegral.integral_add (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _)]
      exact intervalIntegral.integral_congr fun x _ => by simp [H, sub_eq_add_neg]
    simp only [intervalIntegral.integral_neg]
    have hV_cancel : (∫ y in y₁..y₂, ((((u - ε : ℝ) : ℂ) + (y : ℂ) * Complex.I) - w)⁻¹ *
          φ (((u - ε : ℝ) : ℂ) + (y : ℂ) * Complex.I)) +
        (∫ y in y₁..y₂, -((((u + ε : ℝ) : ℂ) + (y : ℂ) * Complex.I) - w)⁻¹ *
          φ (((u + ε : ℝ) : ℂ) + (y : ℂ) * Complex.I)) +
        (-(∫ y in y₁..(v - ε), V y)) + (-(∫ y in (v + ε)..y₂, V y)) =
        ∫ y in (v - ε)..(v + ε), V y := by
      rw [hV_add1, hV_split]; ring
    calc _ = (((∫ y in y₁..y₂, ((((u - ε : ℝ) : ℂ) + (y : ℂ) * Complex.I) - w)⁻¹ *
                  φ (((u - ε : ℝ) : ℂ) + (y : ℂ) * Complex.I)) +
                (∫ y in y₁..y₂, -((((u + ε : ℝ) : ℂ) + (y : ℂ) * Complex.I) - w)⁻¹ *
                  φ (((u + ε : ℝ) : ℂ) + (y : ℂ) * Complex.I)) +
                (-(∫ y in y₁..(v - ε), V y)) + (-(∫ y in (v + ε)..y₂, V y))) +
              Complex.I * ((∫ x in (u - ε)..(u + ε), (((x : ℂ) + ((v - ε : ℝ) : ℂ) * Complex.I) - w)⁻¹ *
                  φ ((x : ℂ) + ((v - ε : ℝ) : ℂ) * Complex.I)) +
                (∫ x in (u - ε)..(u + ε), -(((x : ℂ) + ((v + ε : ℝ) : ℂ) * Complex.I) - w)⁻¹ *
                  φ ((x : ℂ) + ((v + ε : ℝ) : ℂ) * Complex.I)))) / 2 := by ring
      _ = _ := by rw [hV_cancel, hH_comb]
  -- Step 3: Evaluate the constant-`φ w` part of `V` and `H` via `integral_square_side_eq_pi`.
  have hV_const : (∫ y in (v - ε)..(v + ε),
      (((((u - ε : ℝ) : ℂ) + (y : ℂ) * Complex.I) - w)⁻¹ -
       ((((u + ε : ℝ) : ℂ) + (y : ℂ) * Complex.I) - w)⁻¹) * φ w) = -((Real.pi : ℂ) * φ w) := by
    rw [intervalIntegral.integral_mul_const]
    have hshift : (∫ y in (v - ε)..(v + ε),
        (((((u - ε : ℝ) : ℂ) + (y : ℂ) * Complex.I) - w)⁻¹ -
         ((((u + ε : ℝ) : ℂ) + (y : ℂ) * Complex.I) - w)⁻¹)) =
        ∫ t in (-ε)..ε, ((-(2 * ε) / (ε ^ 2 + t ^ 2) : ℝ) : ℂ) := by
      have hcomp := intervalIntegral.integral_comp_add_left
        (f := fun y : ℝ => ((((u - ε : ℝ) : ℂ) + (y : ℂ) * Complex.I) - w)⁻¹ -
                           ((((u + ε : ℝ) : ℂ) + (y : ℂ) * Complex.I) - w)⁻¹) v (a := -ε) (b := ε)
      have h1 : v + -ε = v - ε := by ring
      rw [h1] at hcomp
      rw [← hcomp]
      refine intervalIntegral.integral_congr fun t _ => ?_
      rw [hw_eq]
      have hd1 : (((u - ε : ℝ) : ℂ) + ((v + t : ℝ) : ℂ) * Complex.I) - ((u : ℂ) + (v : ℂ) * Complex.I) =
          -(ε : ℂ) + (t : ℂ) * Complex.I := by push_cast; ring
      have hd2 : (((u + ε : ℝ) : ℂ) + ((v + t : ℝ) : ℂ) * Complex.I) - ((u : ℂ) + (v : ℂ) * Complex.I) =
          (ε : ℂ) + (t : ℂ) * Complex.I := by push_cast; ring
      rw [hd1, hd2]
      have hne1 : -(ε : ℂ) + (t : ℂ) * Complex.I ≠ 0 := by
        intro h0; have := congr_arg Complex.re h0; simp at this; linarith
      have hne2 : (ε : ℂ) + (t : ℂ) * Complex.I ≠ 0 := by
        intro h0; have := congr_arg Complex.re h0; simp at this; linarith
      have hden : (ε : ℂ) ^ 2 + (t : ℂ) ^ 2 ≠ 0 := by
        exact_mod_cast (show ε ^ 2 + t ^ 2 ≠ 0 by positivity)
      push_cast
      field_simp [hne1, hne2, hden]
      ring_nf; rw [Complex.I_sq]; ring
    rw [hshift, intervalIntegral.integral_ofReal]
    have hreal : (∫ t in (-ε)..ε, -(2 * ε) / (ε ^ 2 + t ^ 2)) = -Real.pi := by
      have : (fun t : ℝ => -(2 * ε) / (ε ^ 2 + t ^ 2)) = fun t => -((2 * ε) / (ε ^ 2 + t ^ 2)) := by
        ext t; ring
      rw [this, intervalIntegral.integral_neg, integral_square_side_eq_pi hε_pos]
    rw [hreal]; push_cast; ring
  have hH_const : Complex.I * (∫ x in (u - ε)..(u + ε),
      ((((x : ℂ) + ((v - ε : ℝ) : ℂ) * Complex.I) - w)⁻¹ -
       (((x : ℂ) + ((v + ε : ℝ) : ℂ) * Complex.I) - w)⁻¹) * φ w) = -((Real.pi : ℂ) * φ w) := by
    rw [intervalIntegral.integral_mul_const]
    have hshift : Complex.I * (∫ x in (u - ε)..(u + ε),
        ((((x : ℂ) + ((v - ε : ℝ) : ℂ) * Complex.I) - w)⁻¹ -
         (((x : ℂ) + ((v + ε : ℝ) : ℂ) * Complex.I) - w)⁻¹)) =
        ∫ t in (-ε)..ε, ((-(2 * ε) / (ε ^ 2 + t ^ 2) : ℝ) : ℂ) := by
      rw [← intervalIntegral.integral_const_mul]
      have hcomp := intervalIntegral.integral_comp_add_left
        (f := fun x : ℝ => Complex.I * ((((x : ℂ) + ((v - ε : ℝ) : ℂ) * Complex.I) - w)⁻¹ -
                                        (((x : ℂ) + ((v + ε : ℝ) : ℂ) * Complex.I) - w)⁻¹))
        u (a := -ε) (b := ε)
      have h1 : u + -ε = u - ε := by ring
      rw [h1] at hcomp
      rw [← hcomp]
      refine intervalIntegral.integral_congr fun t _ => ?_
      rw [hw_eq]
      have hd1 : (((u + t : ℝ) : ℂ) + ((v - ε : ℝ) : ℂ) * Complex.I) - ((u : ℂ) + (v : ℂ) * Complex.I) =
          (t : ℂ) - (ε : ℂ) * Complex.I := by push_cast; ring
      have hd2 : (((u + t : ℝ) : ℂ) + ((v + ε : ℝ) : ℂ) * Complex.I) - ((u : ℂ) + (v : ℂ) * Complex.I) =
          (t : ℂ) + (ε : ℂ) * Complex.I := by push_cast; ring
      rw [hd1, hd2]
      have hne1 : (t : ℂ) - (ε : ℂ) * Complex.I ≠ 0 := by
        intro h0; have := congr_arg Complex.im h0; simp at this; linarith
      have hne2 : (t : ℂ) + (ε : ℂ) * Complex.I ≠ 0 := by
        intro h0; have := congr_arg Complex.im h0; simp at this; linarith
      have hprod : ((t : ℂ) - (ε : ℂ) * Complex.I) * ((t : ℂ) + (ε : ℂ) * Complex.I) =
          (ε : ℂ) ^ 2 + (t : ℂ) ^ 2 := by
        ring_nf; rw [Complex.I_sq]; ring
      rw [inv_sub_inv hne1 hne2, hprod]
      push_cast
      rw [mul_div_assoc']
      congr 1
      ring_nf; rw [Complex.I_sq]; ring
    have hmul : Complex.I * ((∫ x in (u - ε)..(u + ε),
        ((((x : ℂ) + ((v - ε : ℝ) : ℂ) * Complex.I) - w)⁻¹ -
         (((x : ℂ) + ((v + ε : ℝ) : ℂ) * Complex.I) - w)⁻¹)) * φ w) =
        (Complex.I * (∫ x in (u - ε)..(u + ε),
          ((((x : ℂ) + ((v - ε : ℝ) : ℂ) * Complex.I) - w)⁻¹ -
           (((x : ℂ) + ((v + ε : ℝ) : ℂ) * Complex.I) - w)⁻¹))) * φ w := by ring
    rw [hmul, hshift, intervalIntegral.integral_ofReal]
    have hreal : (∫ t in (-ε)..ε, -(2 * ε) / (ε ^ 2 + t ^ 2)) = -Real.pi := by
      have : (fun t : ℝ => -(2 * ε) / (ε ^ 2 + t ^ 2)) = fun t => -((2 * ε) / (ε ^ 2 + t ^ 2)) := by
        ext t; ring
      rw [this, intervalIntegral.integral_neg, integral_square_side_eq_pi hε_pos]
    rw [hreal]; push_cast; ring
  -- Step 4: Bound the remainder `V - V_const`, `H - H_const`, and `∫_{Q_ε} g`.
  have hQ_bound : ‖∫ z in rectSet (u - ε) (u + ε) (v - ε) (v + ε), g z ∂(volume : Measure ℂ)‖ ≤ η / 4 := by
    have hQ_sub_R : rectSet (u - ε) (u + ε) (v - ε) (v + ε) ⊆ rectSet x₁ x₂ y₁ y₂ := by
      intro z hz
      exact ⟨⟨le_trans hε_ux1 hz.1.1, le_trans hz.1.2 hε_ux2⟩,
             ⟨le_trans hε_vy1 hz.2.1, le_trans hz.2.2 hε_vy2⟩⟩
    have hQ_sub_ball : rectSet (u - ε) (u + ε) (v - ε) (v + ε) ⊆ Metric.ball w (2 * ε) := by
      intro z hz
      rw [Metric.mem_ball, Complex.dist_eq]
      have hre : |z.re - w.re| ≤ ε := abs_le.mpr ⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩
      have him : |z.im - w.im| ≤ ε := abs_le.mpr ⟨by linarith [hz.2.1], by linarith [hz.2.2]⟩
      have hsq : ‖z - w‖ ^ 2 ≤ 2 * ε ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        simp only [Complex.sub_re, Complex.sub_im]
        have h1 : (z.re - w.re) ^ 2 ≤ ε ^ 2 := by nlinarith [sq_abs (z.re - w.re), abs_nonneg (z.re - w.re)]
        have h2 : (z.im - w.im) ^ 2 ≤ ε ^ 2 := by nlinarith [sq_abs (z.im - w.im), abs_nonneg (z.im - w.im)]
        nlinarith
      have hlt : ‖z - w‖ ^ 2 < (2 * ε) ^ 2 := by nlinarith
      nlinarith [norm_nonneg (z - w)]
    have h1 := norm_integral_le_integral_norm
      (f := g) (μ := (volume : Measure ℂ).restrict (rectSet (u - ε) (u + ε) (v - ε) (v + ε)))
    have h2 : (∫ z in rectSet (u - ε) (u + ε) (v - ε) (v + ε), ‖g z‖ ∂(volume : Measure ℂ)) ≤
        32 * M * ε := by
      rw [← ENNReal.ofReal_le_ofReal_iff (by positivity)]
      rw [ofReal_integral_eq_lintegral_ofReal (hg_int.mono_set hQ_sub_R).norm
            (Filter.Eventually.of_forall fun _ => norm_nonneg _)]
      calc ∫⁻ z in rectSet (u - ε) (u + ε) (v - ε) (v + ε), ENNReal.ofReal ‖g z‖ ∂(volume : Measure ℂ)
          ≤ ∫⁻ z in rectSet (u - ε) (u + ε) (v - ε) (v + ε),
              ENNReal.ofReal M * ENNReal.ofReal ‖z - w‖⁻¹ ∂(volume : Measure ℂ) := by
            refine setLIntegral_mono' (measurableSet_rectSet _ _ _ _) fun z hz => ?_
            rw [← ENNReal.ofReal_mul (le_of_lt hM_pos)]
            apply ENNReal.ofReal_le_ofReal
            dsimp only [g]; rw [norm_mul, norm_inv, mul_comm]
            exact mul_le_mul_of_nonneg_right (hM_bound z (hQ_sub_R hz)) (inv_nonneg.mpr (norm_nonneg _))
        _ = ENNReal.ofReal M * ∫⁻ z in rectSet (u - ε) (u + ε) (v - ε) (v + ε),
              ENNReal.ofReal ‖z - w‖⁻¹ ∂(volume : Measure ℂ) :=
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
        _ ≤ ENNReal.ofReal M * ∫⁻ z in Metric.ball w (2 * ε),
              ENNReal.ofReal ‖z - w‖⁻¹ ∂(volume : Measure ℂ) :=
            mul_le_mul_of_nonneg_left (lintegral_mono_set hQ_sub_ball) zero_le
        _ ≤ ENNReal.ofReal M * ENNReal.ofReal (16 * (2 * ε)) :=
            mul_le_mul_of_nonneg_left (ball_inv_norm_lintegral_le w (by positivity)) zero_le
        _ = ENNReal.ofReal (32 * M * ε) := by
            rw [← ENNReal.ofReal_mul (le_of_lt hM_pos)]; congr 1; ring
    linarith
  -- Helper: bound on `φ z - φ w` when `z ∈ rectSet (u - ε) (u + ε) (v - ε) (v + ε)`
  have hφ_close : ∀ z ∈ rectSet (u - ε) (u + ε) (v - ε) (v + ε), ‖φ z - φ w‖ ≤ η / 16 := by
    intro z hz
    have hdist : dist z w < δ := by
      rw [Complex.dist_eq]
      have hre : |z.re - w.re| ≤ ε := abs_le.mpr ⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩
      have him : |z.im - w.im| ≤ ε := abs_le.mpr ⟨by linarith [hz.2.1], by linarith [hz.2.2]⟩
      have hsq : ‖z - w‖ ^ 2 < (2 * ε) ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        simp only [Complex.sub_re, Complex.sub_im]
        have h1 : (z.re - w.re) ^ 2 ≤ ε ^ 2 := by nlinarith [sq_abs (z.re - w.re), abs_nonneg (z.re - w.re)]
        have h2 : (z.im - w.im) ^ 2 ≤ ε ^ 2 := by nlinarith [sq_abs (z.im - w.im), abs_nonneg (z.im - w.im)]
        nlinarith
      have hlt : ‖z - w‖ < 2 * ε := by nlinarith [norm_nonneg (z - w)]
      linarith
    exact le_of_lt (by simpa [dist_eq_norm] using hδ hdist)
  have hV_rem_bound : ‖(∫ y in (v - ε)..(v + ε), V y) - (-((Real.pi : ℂ) * φ w))‖ ≤ η / 4 := by
    rw [← hV_const]
    have hc_const : Continuous (fun y : ℝ =>
        (((((u - ε : ℝ) : ℂ) + (y : ℂ) * Complex.I) - w)⁻¹ -
         ((((u + ε : ℝ) : ℂ) + (y : ℂ) * Complex.I) - w)⁻¹) * φ w) := by
      refine (Continuous.sub ?_ ?_).mul continuous_const
      · refine Continuous.inv₀ ((continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).sub continuous_const) fun y h0 => ?_
        have := congr_arg Complex.re h0; simp [u] at this; linarith
      · refine Continuous.inv₀ ((continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).sub continuous_const) fun y h0 => ?_
        have := congr_arg Complex.re h0; simp [u] at this; linarith
    rw [← intervalIntegral.integral_sub (hV_cont.intervalIntegrable _ _) (hc_const.intervalIntegrable _ _)]
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := v - ε) (b := v + ε)
      (C := (2 / ε) * (η / 16)) (f := fun y => V y -
        (((((u - ε : ℝ) : ℂ) + (y : ℂ) * Complex.I) - w)⁻¹ -
         ((((u + ε : ℝ) : ℂ) + (y : ℂ) * Complex.I) - w)⁻¹) * φ w) ?_
    · calc ‖_‖ ≤ (2 / ε) * (η / 16) * |v + ε - (v - ε)| := hle
        _ = (2 / ε) * (η / 16) * (2 * ε) := by
            rw [show v + ε - (v - ε) = 2 * ε by ring, abs_of_pos (by positivity)]
        _ = η / 4 := by field_simp; ring
    · intro y hy
      rw [Set.uIoc_of_le (by linarith)] at hy
      have hy_Icc : y ∈ Set.Icc (v - ε) (v + ε) := ⟨le_of_lt hy.1, hy.2⟩
      set z1 : ℂ := ((u - ε : ℝ) : ℂ) + (y : ℂ) * Complex.I
      set z2 : ℂ := ((u + ε : ℝ) : ℂ) + (y : ℂ) * Complex.I
      have hrew : V y - ((z1 - w)⁻¹ - (z2 - w)⁻¹) * φ w =
          (z1 - w)⁻¹ * (φ z1 - φ w) - (z2 - w)⁻¹ * (φ z2 - φ w) := by
        dsimp only [V, z1, z2]; ring
      rw [hrew]
      have hz1_ge : ε ≤ ‖z1 - w‖ := by
        have := Complex.abs_re_le_norm (z1 - w)
        simp only [z1, Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
          Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, u] at this
        rw [show u - ε - u = -ε by ring, abs_neg, abs_of_pos hε_pos] at this
        exact this
      have hz2_ge : ε ≤ ‖z2 - w‖ := by
        have := Complex.abs_re_le_norm (z2 - w)
        simp only [z2, Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
          Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, u] at this
        rw [show u + ε - u = ε by ring, abs_of_pos hε_pos] at this
        exact this
      have hz1_in : z1 ∈ rectSet (u - ε) (u + ε) (v - ε) (v + ε) := by
        refine ⟨⟨by simp [z1], by simp [z1]; linarith⟩, by simpa [z1] using hy_Icc⟩
      have hz2_in : z2 ∈ rectSet (u - ε) (u + ε) (v - ε) (v + ε) := by
        refine ⟨⟨by simp [z2]; linarith, by simp [z2]⟩, by simpa [z2] using hy_Icc⟩
      have hb1 : ‖(z1 - w)⁻¹ * (φ z1 - φ w)‖ ≤ ε⁻¹ * (η / 16) := by
        rw [norm_mul, norm_inv]
        exact mul_le_mul (inv_anti₀ hε_pos hz1_ge) (hφ_close z1 hz1_in) (norm_nonneg _) (by positivity)
      have hb2 : ‖(z2 - w)⁻¹ * (φ z2 - φ w)‖ ≤ ε⁻¹ * (η / 16) := by
        rw [norm_mul, norm_inv]
        exact mul_le_mul (inv_anti₀ hε_pos hz2_ge) (hφ_close z2 hz2_in) (norm_nonneg _) (by positivity)
      calc ‖(z1 - w)⁻¹ * (φ z1 - φ w) - (z2 - w)⁻¹ * (φ z2 - φ w)‖
          ≤ ‖(z1 - w)⁻¹ * (φ z1 - φ w)‖ + ‖(z2 - w)⁻¹ * (φ z2 - φ w)‖ := norm_sub_le _ _
        _ ≤ ε⁻¹ * (η / 16) + ε⁻¹ * (η / 16) := add_le_add hb1 hb2
        _ = (2 / ε) * (η / 16) := by ring
  have hH_rem_bound : ‖Complex.I * (∫ x in (u - ε)..(u + ε), H x) - (-((Real.pi : ℂ) * φ w))‖ ≤ η / 4 := by
    rw [← hH_const, ← mul_sub, norm_mul, Complex.norm_I, one_mul]
    have hc_const : Continuous (fun x : ℝ =>
        ((((x : ℂ) + ((v - ε : ℝ) : ℂ) * Complex.I) - w)⁻¹ -
         (((x : ℂ) + ((v + ε : ℝ) : ℂ) * Complex.I) - w)⁻¹) * φ w) := by
      refine (Continuous.sub ?_ ?_).mul continuous_const
      · refine Continuous.inv₀ ((Complex.continuous_ofReal.add continuous_const).sub continuous_const) fun x h0 => ?_
        have := congr_arg Complex.im h0; simp [v] at this; linarith
      · refine Continuous.inv₀ ((Complex.continuous_ofReal.add continuous_const).sub continuous_const) fun x h0 => ?_
        have := congr_arg Complex.im h0; simp [v] at this; linarith
    rw [← intervalIntegral.integral_sub (hH_cont.intervalIntegrable _ _) (hc_const.intervalIntegrable _ _)]
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := u - ε) (b := u + ε)
      (C := (2 / ε) * (η / 16)) (f := fun x => H x -
        ((((x : ℂ) + ((v - ε : ℝ) : ℂ) * Complex.I) - w)⁻¹ -
         (((x : ℂ) + ((v + ε : ℝ) : ℂ) * Complex.I) - w)⁻¹) * φ w) ?_
    · calc ‖_‖ ≤ (2 / ε) * (η / 16) * |u + ε - (u - ε)| := hle
        _ = (2 / ε) * (η / 16) * (2 * ε) := by
            rw [show u + ε - (u - ε) = 2 * ε by ring, abs_of_pos (by positivity)]
        _ = η / 4 := by field_simp; ring
    · intro x hx
      rw [Set.uIoc_of_le (by linarith)] at hx
      have hx_Icc : x ∈ Set.Icc (u - ε) (u + ε) := ⟨le_of_lt hx.1, hx.2⟩
      set z1 : ℂ := (x : ℂ) + ((v - ε : ℝ) : ℂ) * Complex.I
      set z2 : ℂ := (x : ℂ) + ((v + ε : ℝ) : ℂ) * Complex.I
      have hrew : H x - ((z1 - w)⁻¹ - (z2 - w)⁻¹) * φ w =
          (z1 - w)⁻¹ * (φ z1 - φ w) - (z2 - w)⁻¹ * (φ z2 - φ w) := by
        dsimp only [H, z1, z2]; ring
      rw [hrew]
      have hz1_ge : ε ≤ ‖z1 - w‖ := by
        have := Complex.abs_im_le_norm (z1 - w)
        simp only [z1, Complex.sub_im, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
          Complex.ofReal_re, Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, zero_add, v] at this
        rw [show v - ε - v = -ε by ring, abs_neg, abs_of_pos hε_pos] at this
        exact this
      have hz2_ge : ε ≤ ‖z2 - w‖ := by
        have := Complex.abs_im_le_norm (z2 - w)
        simp only [z2, Complex.sub_im, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
          Complex.ofReal_re, Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, zero_add, v] at this
        rw [show v + ε - v = ε by ring, abs_of_pos hε_pos] at this
        exact this
      have hz1_in : z1 ∈ rectSet (u - ε) (u + ε) (v - ε) (v + ε) := by
        refine ⟨by simpa [z1] using hx_Icc, ⟨by simp [z1], by simp [z1]; linarith⟩⟩
      have hz2_in : z2 ∈ rectSet (u - ε) (u + ε) (v - ε) (v + ε) := by
        refine ⟨by simpa [z2] using hx_Icc, ⟨by simp [z2]; linarith, by simp [z2]⟩⟩
      have hb1 : ‖(z1 - w)⁻¹ * (φ z1 - φ w)‖ ≤ ε⁻¹ * (η / 16) := by
        rw [norm_mul, norm_inv]
        exact mul_le_mul (inv_anti₀ hε_pos hz1_ge) (hφ_close z1 hz1_in) (norm_nonneg _) (by positivity)
      have hb2 : ‖(z2 - w)⁻¹ * (φ z2 - φ w)‖ ≤ ε⁻¹ * (η / 16) := by
        rw [norm_mul, norm_inv]
        exact mul_le_mul (inv_anti₀ hε_pos hz2_ge) (hφ_close z2 hz2_in) (norm_nonneg _) (by positivity)
      calc ‖(z1 - w)⁻¹ * (φ z1 - φ w) - (z2 - w)⁻¹ * (φ z2 - φ w)‖
          ≤ ‖(z1 - w)⁻¹ * (φ z1 - φ w)‖ + ‖(z2 - w)⁻¹ * (φ z2 - φ w)‖ := norm_sub_le _ _
        _ ≤ ε⁻¹ * (η / 16) + ε⁻¹ * (η / 16) := add_le_add hb1 hb2
        _ = (2 / ε) * (η / 16) := by ring
  -- Step 5: Combine all 3 bounds!
  rw [hsplit, hsum_ext]
  have halg : ((∫ y in (v - ε)..(v + ε), V y) + Complex.I * (∫ x in (u - ε)..(u + ε), H x)) / 2 +
      (∫ z in rectSet (u - ε) (u + ε) (v - ε) (v + ε), g z ∂(volume : Measure ℂ)) -
      (-((Real.pi : ℂ) * φ w)) =
      (((∫ y in (v - ε)..(v + ε), V y) - (-((Real.pi : ℂ) * φ w))) +
       (Complex.I * (∫ x in (u - ε)..(u + ε), H x) - (-((Real.pi : ℂ) * φ w)))) / 2 +
      (∫ z in rectSet (u - ε) (u + ε) (v - ε) (v + ε), g z ∂(volume : Measure ℂ)) := by ring
  rw [halg]
  calc ‖(((∫ y in (v - ε)..(v + ε), V y) - (-((Real.pi : ℂ) * φ w))) +
          (Complex.I * (∫ x in (u - ε)..(u + ε), H x) - (-((Real.pi : ℂ) * φ w)))) / 2 +
         (∫ z in rectSet (u - ε) (u + ε) (v - ε) (v + ε), g z ∂(volume : Measure ℂ))‖
      ≤ ‖(((∫ y in (v - ε)..(v + ε), V y) - (-((Real.pi : ℂ) * φ w))) +
          (Complex.I * (∫ x in (u - ε)..(u + ε), H x) - (-((Real.pi : ℂ) * φ w)))) / 2‖ +
        ‖∫ z in rectSet (u - ε) (u + ε) (v - ε) (v + ε), g z ∂(volume : Measure ℂ)‖ := norm_add_le _ _
    _ = ‖((∫ y in (v - ε)..(v + ε), V y) - (-((Real.pi : ℂ) * φ w))) +
          (Complex.I * (∫ x in (u - ε)..(u + ε), H x) - (-((Real.pi : ℂ) * φ w)))‖ / 2 +
        ‖∫ z in rectSet (u - ε) (u + ε) (v - ε) (v + ε), g z ∂(volume : Measure ℂ)‖ := by
        rw [norm_div, Complex.norm_ofNat]
    _ ≤ (‖(∫ y in (v - ε)..(v + ε), V y) - (-((Real.pi : ℂ) * φ w))‖ +
         ‖Complex.I * (∫ x in (u - ε)..(u + ε), H x) - (-((Real.pi : ℂ) * φ w))‖) / 2 +
        ‖∫ z in rectSet (u - ε) (u + ε) (v - ε) (v + ε), g z ∂(volume : Measure ℂ)‖ := by
        gcongr; exact norm_add_le _ _
    _ ≤ (η / 4 + η / 4) / 2 + η / 4 := by linarith
    _ ≤ η := by linarith

#print axioms rect_pompeiu_inside_eq


/-- Uniform `L¹` bound for `z ↦ ‖z - w‖⁻¹` on any closed rectangle `rectSet x₁ x₂ y₁ y₂`,
independent of `w ∈ ℂ`. -/
lemma rectSet_inv_norm_lintegral_uniform_bound (x₁ x₂ y₁ y₂ : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ w : ℂ,
      ∫⁻ z in rectSet x₁ x₂ y₁ y₂, ENNReal.ofReal ‖z - w‖⁻¹ ∂(volume : Measure ℂ) ≤
        ENNReal.ofReal C := by
  have hcomp := isCompact_rectSet x₁ x₂ y₁ y₂
  obtain ⟨R0, hR0⟩ := hcomp.isBounded.subset_ball (0 : ℂ)
  set R := max R0 1
  have hR_pos : 0 < R := by positivity
  have hsub0 : rectSet x₁ x₂ y₁ y₂ ⊆ Metric.ball (0 : ℂ) R :=
    Set.Subset.trans hR0 (Metric.ball_subset_ball (le_max_left R0 1))
  have hvol_lt : (volume : Measure ℂ) (rectSet x₁ x₂ y₁ y₂) < ⊤ := hcomp.measure_lt_top
  set V := ((volume : Measure ℂ) (rectSet x₁ x₂ y₁ y₂)).toReal
  refine ⟨max (16 * (3 * R)) (R⁻¹ * V) + 1, by positivity, fun w => ?_⟩
  by_cases hw : ‖w‖ ≤ 2 * R
  · have hsub_w : rectSet x₁ x₂ y₁ y₂ ⊆ Metric.ball w (3 * R) := by
      intro z hz
      rw [Metric.mem_ball, Complex.dist_eq]
      have hzR : ‖z‖ < R := by simpa [Metric.mem_ball, Complex.dist_eq] using hsub0 hz
      calc ‖z - w‖ ≤ ‖z‖ + ‖w‖ := norm_sub_le z w
        _ < R + 2 * R := by linarith
        _ = 3 * R := by ring
    calc ∫⁻ z in rectSet x₁ x₂ y₁ y₂, ENNReal.ofReal ‖z - w‖⁻¹ ∂(volume : Measure ℂ)
        ≤ ∫⁻ z in Metric.ball w (3 * R), ENNReal.ofReal ‖z - w‖⁻¹ ∂(volume : Measure ℂ) :=
          lintegral_mono_set hsub_w
      _ ≤ ENNReal.ofReal (16 * (3 * R)) := ball_inv_norm_lintegral_le w (by positivity)
      _ ≤ ENNReal.ofReal (max (16 * (3 * R)) (R⁻¹ * V) + 1) :=
          ENNReal.ofReal_le_ofReal (by linarith [le_max_left (16 * (3 * R)) (R⁻¹ * V)])
  · push Not at hw
    have hpt : ∀ z ∈ rectSet x₁ x₂ y₁ y₂, ENNReal.ofReal ‖z - w‖⁻¹ ≤ ENNReal.ofReal R⁻¹ := by
      intro z hz
      have hzR : ‖z‖ < R := by simpa [Metric.mem_ball, Complex.dist_eq] using hsub0 hz
      have hge : R ≤ ‖z - w‖ := by
        have htri := norm_sub_norm_le w z
        rw [norm_sub_rev] at htri
        linarith
      exact ENNReal.ofReal_le_ofReal (inv_anti₀ hR_pos hge)
    calc ∫⁻ z in rectSet x₁ x₂ y₁ y₂, ENNReal.ofReal ‖z - w‖⁻¹ ∂(volume : Measure ℂ)
        ≤ ∫⁻ _ in rectSet x₁ x₂ y₁ y₂, ENNReal.ofReal R⁻¹ ∂(volume : Measure ℂ) :=
          setLIntegral_mono' (measurableSet_rectSet _ _ _ _) hpt
      _ = ENNReal.ofReal R⁻¹ * (volume : Measure ℂ) (rectSet x₁ x₂ y₁ y₂) := by
          rw [setLIntegral_const]
      _ = ENNReal.ofReal R⁻¹ * ENNReal.ofReal V := by
          rw [ENNReal.ofReal_toReal (ne_of_lt hvol_lt)]
      _ = ENNReal.ofReal (R⁻¹ * V) := (ENNReal.ofReal_mul (by positivity)).symm
      _ ≤ ENNReal.ofReal (max (16 * (3 * R)) (R⁻¹ * V) + 1) :=
          ENNReal.ofReal_le_ofReal (by linarith [le_max_right (16 * (3 * R)) (R⁻¹ * V)])

/-- Theorem 3A (Cauchy–Pompeiu Support Vanishing on Zero-Boundary Rectangles):
If `ρ` is a finite Borel measure on `ℂ` with `ρ (rectSet \ openRectSet) = 0`, `F'` is holomorphic
with continuous derivative on `rectSet x₁ x₂ y₁ y₂`, and `F' =ᵐ[volume.restrict rectSet] C_ρ`,
then `ρ (openRectSet x₁ x₂ y₁ y₂) = 0`. -/
theorem rho_vanishing_on_rect_of_ae_cauchy {x₁ x₂ y₁ y₂ : ℝ} (hx : x₁ < x₂) (hy : y₁ < y₂)
    (ρ : Measure ℂ) [IsFiniteMeasure ρ]
    (hbdry : ρ (rectSet x₁ x₂ y₁ y₂ \ openRectSet x₁ x₂ y₁ y₂) = 0)
    (F' : ℂ → ℂ)
    (hF_diff : ∀ x ∈ Set.Icc x₁ x₂, ∀ y ∈ Set.Icc y₁ y₂,
      DifferentiableAt ℂ F' ((x : ℂ) + (y : ℂ) * Complex.I))
    (hF_cont : ContinuousOn (fun p : ℝ × ℝ => F' ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I))
      (Set.Icc x₁ x₂ ×ˢ Set.Icc y₁ y₂))
    (hF'_cont : ContinuousOn (fun p : ℝ × ℝ => deriv F' ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I))
      (Set.Icc x₁ x₂ ×ˢ Set.Icc y₁ y₂))
    (hae : F' =ᵐ[(volume : Measure ℂ).restrict (rectSet x₁ x₂ y₁ y₂)]
      (fun z => ∫ w : ℂ, (z - w)⁻¹ ∂ρ)) :
    ρ (openRectSet x₁ x₂ y₁ y₂) = 0 := by
  let R := rectSet x₁ x₂ y₁ y₂
  let U := openRectSet x₁ x₂ y₁ y₂
  have hcont_dbar : Continuous (dbarBump2D x₁ x₂ y₁ y₂) := by
    unfold dbarBump2D bump1D bump1D'; fun_prop
  -- Step 1: `∫ z in R, F' z * dbarBump2D z ∂volume = 0`.
  have hF_cont_R : ContinuousOn F' R := by
    have hcomp : F' = (fun p : ℝ × ℝ => F' ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I)) ∘
        (fun z : ℂ => (z.re, z.im)) := by
      ext z; simp [Complex.re_add_im]
    rw [hcomp]
    refine hF_cont.comp (Complex.continuous_re.prodMk Complex.continuous_im).continuousOn ?_
    intro z hz; exact ⟨hz.1, hz.2⟩
  have hF_int : IntegrableOn (fun z => F' z * dbarBump2D x₁ x₂ y₁ y₂ z) R (volume : Measure ℂ) :=
    (hF_cont_R.mul hcont_dbar.continuousOn).integrableOn_compact (isCompact_rectSet x₁ x₂ y₁ y₂)
  have hLHS_zero : (∫ z in R, F' z * dbarBump2D x₁ x₂ y₁ y₂ z ∂(volume : Measure ℂ)) = 0 := by
    rw [integral_rect_eq_iterated (le_of_lt hx) (le_of_lt hy) hF_int]
    exact rect_dbar_holomorphic_zero (le_of_lt hx) (le_of_lt hy) hF_diff hF_cont hF'_cont
  -- Step 2: Product integrability of `(z, w) ↦ (z - w)⁻¹ * dbarBump2D z` on `(volume.restrict R).prod ρ`.
  obtain ⟨M0, hM0⟩ := (isCompact_rectSet x₁ x₂ y₁ y₂).exists_bound_of_continuousOn hcont_dbar.continuousOn
  set M := max M0 0
  obtain ⟨C, hC_pos, hC⟩ := rectSet_inv_norm_lintegral_uniform_bound x₁ x₂ y₁ y₂
  have hprod_int : Integrable (fun p : ℂ × ℂ => (p.1 - p.2)⁻¹ * dbarBump2D x₁ x₂ y₁ y₂ p.1)
      (((volume : Measure ℂ).restrict R).prod ρ) := by
    have hmeas : Measurable (fun p : ℂ × ℂ => (p.1 - p.2)⁻¹ * dbarBump2D x₁ x₂ y₁ y₂ p.1) :=
      ((measurable_fst.sub measurable_snd).inv).mul (hcont_dbar.measurable.comp measurable_fst)
    refine ⟨hmeas.aestronglyMeasurable, ?_⟩
    unfold HasFiniteIntegral
    rw [lintegral_prod_symm _ hmeas.enorm.aemeasurable]
    have hinner : ∀ w : ℂ,
        ∫⁻ z in R, ‖(z - w)⁻¹ * dbarBump2D x₁ x₂ y₁ y₂ z‖ₑ ∂(volume : Measure ℂ) ≤
          ENNReal.ofReal M * ENNReal.ofReal C := by
      intro w
      calc ∫⁻ z in R, ‖(z - w)⁻¹ * dbarBump2D x₁ x₂ y₁ y₂ z‖ₑ ∂(volume : Measure ℂ)
          ≤ ∫⁻ z in R, ENNReal.ofReal M * ENNReal.ofReal ‖z - w‖⁻¹ ∂(volume : Measure ℂ) := by
            refine setLIntegral_mono' (measurableSet_rectSet _ _ _ _) fun z hz => ?_
            rw [← ofReal_norm, norm_mul, norm_inv, ← ENNReal.ofReal_mul (le_max_right M0 0)]
            apply ENNReal.ofReal_le_ofReal
            rw [mul_comm]
            exact mul_le_mul_of_nonneg_right (le_trans (hM0 z hz) (le_max_left M0 0))
              (inv_nonneg.mpr (norm_nonneg _))
        _ = ENNReal.ofReal M * ∫⁻ z in R, ENNReal.ofReal ‖z - w‖⁻¹ ∂(volume : Measure ℂ) :=
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
        _ ≤ ENNReal.ofReal M * ENNReal.ofReal C :=
            mul_le_mul_of_nonneg_left (hC w) zero_le
    calc ∫⁻ w, ∫⁻ z in R, ‖(z - w)⁻¹ * dbarBump2D x₁ x₂ y₁ y₂ z‖ₑ ∂(volume : Measure ℂ) ∂ρ
        ≤ ∫⁻ _, ENNReal.ofReal M * ENNReal.ofReal C ∂ρ := lintegral_mono hinner
      _ = ENNReal.ofReal M * ENNReal.ofReal C * ρ Set.univ := by rw [lintegral_const]
      _ < ⊤ := ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)
          (measure_lt_top ρ Set.univ)
  -- Step 3: Equate `LHS = 0` with the Fubini-swapped integral over `w ∂ρ`.
  have hFubini_zero :
      (∫ w : ℂ, (∫ z in R, (z - w)⁻¹ * dbarBump2D x₁ x₂ y₁ y₂ z ∂(volume : Measure ℂ)) ∂ρ) = 0 := by
    rw [← MeasureTheory.integral_integral_swap hprod_int]
    have hcongr : (fun z : ℂ => ∫ w : ℂ, (z - w)⁻¹ * dbarBump2D x₁ x₂ y₁ y₂ z ∂ρ) =ᵐ[(volume : Measure ℂ).restrict R]
        (fun z : ℂ => F' z * dbarBump2D x₁ x₂ y₁ y₂ z) := by
      filter_upwards [hae] with z hz
      rw [integral_mul_const, hz]
    rw [integral_congr_ae hcongr, hLHS_zero]
  -- Step 4: Evaluate inner integral for `ρ`-a.e. `w` via `rect_pompeiu_inside_eq` & `rect_pompeiu_outside_zero`.
  have hinner_ae :
      (fun w : ℂ => ∫ z in R, (z - w)⁻¹ * dbarBump2D x₁ x₂ y₁ y₂ z ∂(volume : Measure ℂ)) =ᵐ[ρ]
      Set.indicator U (fun w : ℂ => -((Real.pi : ℂ) * (bump2D x₁ x₂ y₁ y₂ w : ℂ))) := by
    have hae_not_bdry : ∀ᵐ w ∂ρ, w ∉ R \ U := by
      rw [ae_iff]; convert hbdry using 2; ext w; simp [R, U]
    filter_upwards [hae_not_bdry] with w hw
    by_cases hU : w ∈ U
    · simp only [Set.indicator_of_mem hU]
      exact rect_pompeiu_inside_eq hU
    · simp only [Set.indicator_of_notMem hU]
      have hwR : w ∉ R := fun hR => hw ⟨hR, hU⟩
      rw [integral_rect_eq_iterated (le_of_lt hx) (le_of_lt hy)
            (integrableOn_inv_sub_mul_dbar x₁ x₂ y₁ y₂ x₁ x₂ y₁ y₂ w)]
      exact rect_pompeiu_outside_zero (le_of_lt hx) (le_of_lt hy) hwR
  rw [integral_congr_ae hinner_ae, integral_indicator (measurableSet_openRectSet _ _ _ _)] at hFubini_zero
  -- Step 5: Integrability of `bump2D` on `U`, pull out `-π`, and pass from `ℂ` to `ℝ`.
  have hbump_nonneg : ∀ w : ℂ, 0 ≤ bump2D x₁ x₂ y₁ y₂ w := by
    intro w; unfold bump2D bump1D; positivity
  have hbump_pos : ∀ w ∈ U, 0 < bump2D x₁ x₂ y₁ y₂ w := by
    intro w hw; unfold bump2D bump1D
    have h1 : 0 < w.re - x₁ := sub_pos.mpr hw.1.1
    have h2 : 0 < x₂ - w.re := sub_pos.mpr hw.1.2
    have h3 : 0 < w.im - y₁ := sub_pos.mpr hw.2.1
    have h4 : 0 < y₂ - w.im := sub_pos.mpr hw.2.2
    positivity
  have hbump_cont : Continuous (bump2D x₁ x₂ y₁ y₂) := by
    unfold bump2D bump1D; fun_prop
  obtain ⟨B0, hB0⟩ := (isCompact_rectSet x₁ x₂ y₁ y₂).exists_bound_of_continuousOn hbump_cont.continuousOn
  have hbump_int : IntegrableOn (bump2D x₁ x₂ y₁ y₂) U ρ := by
    refine Integrable.mono' (integrable_const (max B0 0)) hbump_cont.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (measurableSet_openRectSet _ _ _ _)] with w hw
    have hwR : w ∈ R := ⟨⟨le_of_lt hw.1.1, le_of_lt hw.1.2⟩, ⟨le_of_lt hw.2.1, le_of_lt hw.2.2⟩⟩
    exact le_trans (hB0 w hwR) (le_max_left B0 0)
  have hreal_zero : (∫ w in U, bump2D x₁ x₂ y₁ y₂ w ∂ρ) = 0 := by
    have hpull : (∫ w in U, -((Real.pi : ℂ) * (bump2D x₁ x₂ y₁ y₂ w : ℂ)) ∂ρ) =
        -((Real.pi : ℂ)) * ((∫ w in U, bump2D x₁ x₂ y₁ y₂ w ∂ρ : ℝ) : ℂ) := by
      simp_rw [← neg_mul]
      rw [integral_const_mul]
      congr 1
      exact Complex.ofRealCLM.integral_comp_comm hbump_int
    rw [hpull] at hFubini_zero
    have hpi_ne : -(Real.pi : ℂ) ≠ 0 := neg_ne_zero.mpr (by exact_mod_cast Real.pi_ne_zero)
    have hcz : ((∫ w in U, bump2D x₁ x₂ y₁ y₂ w ∂ρ : ℝ) : ℂ) = 0 :=
      (mul_eq_zero.mp hFubini_zero).resolve_left hpi_ne
    exact_mod_cast hcz
  -- Step 6: Since `bump2D > 0` everywhere on `U`, `ρ U = 0`.
  have hbump_ae_zero : bump2D x₁ x₂ y₁ y₂ =ᵐ[ρ.restrict U] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (Filter.Eventually.of_forall hbump_nonneg) hbump_int).mp hreal_zero
  have hsub_null : U ⊆ U ∩ {w : ℂ | bump2D x₁ x₂ y₁ y₂ w ≠ 0} := by
    intro w hw; exact ⟨hw, ne_of_gt (hbump_pos w hw)⟩
  have hnull : ρ (U ∩ {w : ℂ | bump2D x₁ x₂ y₁ y₂ w ≠ 0}) = 0 := by
    have h1 : (ρ.restrict U) {w : ℂ | bump2D x₁ x₂ y₁ y₂ w ≠ 0} = 0 := by
      simpa [Filter.EventuallyEq, ae_iff] using hbump_ae_zero
    have hmeas_ne : MeasurableSet {w : ℂ | bump2D x₁ x₂ y₁ y₂ w ≠ 0} :=
      hbump_cont.measurable (measurableSet_singleton 0).compl
    rw [Measure.restrict_apply hmeas_ne, Set.inter_comm] at h1
    exact h1
  exact measure_mono_null hsub_null hnull

/-- Every open interval `(a, b)` contains a point `t` where a finite measure `μ` on `ℝ` has
`μ {t} = 0` (since a finite measure has at most countably many atoms). -/
lemma exists_atom_free_point (μ : Measure ℝ) [IsFiniteMeasure μ] {a b : ℝ} (hab : a < b) :
    ∃ t ∈ Set.Ioo a b, μ {t} = 0 := by
  by_contra hall
  push Not at hall
  -- Every `t ∈ Ioo a b` has `μ {t} > 0`, so `Ioo a b = ⋃ n : ℕ, {t ∈ Ioo a b | 1 / (n + 1) ≤ μ {t}}`.
  have hcover : Set.Ioo a b ⊆ ⋃ n : ℕ, {t ∈ Set.Ioo a b | ENNReal.ofReal (1 / ((n : ℝ) + 1)) ≤ μ {t}} := by
    intro t ht
    have hpos : 0 < μ {t} := pos_iff_ne_zero.mpr (hall t ht)
    have hne_top : μ {t} ≠ ⊤ := measure_ne_top μ {t}
    have hr_pos : 0 < (μ {t}).toReal := ENNReal.toReal_pos (ne_of_gt hpos) hne_top
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hr_pos
    refine Set.mem_iUnion.mpr ⟨n, ht, ?_⟩
    rw [← ENNReal.ofReal_toReal hne_top]
    exact ENNReal.ofReal_le_ofReal (le_of_lt hn)
  -- Each level set `S_n` is finite (else `μ Set.univ = ∞`).
  have hfin : ∀ n : ℕ, ({t ∈ Set.Ioo a b | ENNReal.ofReal (1 / ((n : ℝ) + 1)) ≤ μ {t}}).Finite := by
    intro n
    set S := {t ∈ Set.Ioo a b | ENNReal.ofReal (1 / ((n : ℝ) + 1)) ≤ μ {t}}
    by_contra hinf
    have hinf' : S.Infinite := hinf
    set c : ℝ := 1 / ((n : ℝ) + 1)
    have hc_pos : 0 < c := by positivity
    obtain ⟨K, hK⟩ := exists_nat_gt ((μ Set.univ).toReal / c)
    obtain ⟨F, hF_sub, hF_card⟩ := hinf'.exists_subset_card_eq K
    have hsum_le : ∑ t ∈ F, μ {t} ≤ μ Set.univ := by
      have hdisj : Set.PairwiseDisjoint (F : Set ℝ) (fun t => ({t} : Set ℝ)) := by
        intro x _ y _ hxy; exact Set.disjoint_singleton.mpr hxy
      rw [← measure_biUnion_finset hdisj (fun _ _ => measurableSet_singleton _)]
      exact measure_mono (Set.subset_univ _)
    have hsum_ge : (K : ENNReal) * ENNReal.ofReal c ≤ ∑ t ∈ F, μ {t} := by
      calc (K : ENNReal) * ENNReal.ofReal c
          = ∑ _t ∈ F, ENNReal.ofReal c := by rw [Finset.sum_const, hF_card, nsmul_eq_mul]
        _ ≤ ∑ t ∈ F, μ {t} := Finset.sum_le_sum fun t ht => (hF_sub ht).2
    have hle : (K : ENNReal) * ENNReal.ofReal c ≤ μ Set.univ := le_trans hsum_ge hsum_le
    have hle_real : (K : ℝ) * c ≤ (μ Set.univ).toReal := by
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg K),
          ← ENNReal.ofReal_toReal (measure_ne_top μ Set.univ)] at hle
      exact (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp hle
    have hlt : (μ Set.univ).toReal < (K : ℝ) * c := (div_lt_iff₀ hc_pos).mp hK
    linarith
  have hcount : (Set.Ioo a b).Countable :=
    (Set.countable_iUnion fun n => (hfin n).countable).mono hcover
  have hvol_zero : (volume : Measure ℝ) (Set.Ioo a b) = 0 := hcount.measure_zero volume
  have hvol_pos : 0 < (volume : Measure ℝ) (Set.Ioo a b) := by
    rw [Real.volume_Ioo]; exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)
  exact ne_of_gt hvol_pos hvol_zero

/-- Theorem 3B (Boundary-Free Cauchy–Pompeiu Support Vanishing):
Eliminating the zero-boundary hypothesis `ρ(∂R) = 0` via countable exhaustion by atom-free
subrectangles: if `F'` is holomorphic with continuous derivative on `rectSet x₁ x₂ y₁ y₂` and
`F' =ᵐ[volume.restrict rectSet] C_ρ`, then `ρ (openRectSet x₁ x₂ y₁ y₂) = 0`. -/
theorem rho_vanishing_on_openRect_of_ae_cauchy {x₁ x₂ y₁ y₂ : ℝ} (hx : x₁ < x₂) (hy : y₁ < y₂)
    (ρ : Measure ℂ) [IsFiniteMeasure ρ]
    (F' : ℂ → ℂ)
    (hF_diff : ∀ x ∈ Set.Icc x₁ x₂, ∀ y ∈ Set.Icc y₁ y₂,
      DifferentiableAt ℂ F' ((x : ℂ) + (y : ℂ) * Complex.I))
    (hF_cont : ContinuousOn (fun p : ℝ × ℝ => F' ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I))
      (Set.Icc x₁ x₂ ×ˢ Set.Icc y₁ y₂))
    (hF'_cont : ContinuousOn (fun p : ℝ × ℝ => deriv F' ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I))
      (Set.Icc x₁ x₂ ×ˢ Set.Icc y₁ y₂))
    (hae : F' =ᵐ[(volume : Measure ℂ).restrict (rectSet x₁ x₂ y₁ y₂)]
      (fun z => ∫ w : ℂ, (z - w)⁻¹ ∂ρ)) :
    ρ (openRectSet x₁ x₂ y₁ y₂) = 0 := by
  have : IsFiniteMeasure (ρ.map Complex.re) :=
    Measure.isFiniteMeasure_map ρ Complex.re
  have : IsFiniteMeasure (ρ.map Complex.im) :=
    Measure.isFiniteMeasure_map ρ Complex.im
  -- Any compactly contained open subrectangle `openRectSet a b c d` (with `x₁ < a < b < x₂`,
  -- `y₁ < c < d < y₂`) is enclosed in an atom-free rectangle `rectSet a' b' c' d' ⊆ rectSet`,
  -- hence has `ρ`-measure `0`.
  have hsub_zero : ∀ a b c d : ℝ, x₁ < a → a < b → b < x₂ → y₁ < c → c < d → d < y₂ →
      ρ (openRectSet a b c d) = 0 := by
    intro a b c d h1 h2 h3 h4 h5 h6
    obtain ⟨a', ha', ha0⟩ := exists_atom_free_point (ρ.map Complex.re) h1
    obtain ⟨b', hb', hb0⟩ := exists_atom_free_point (ρ.map Complex.re) h3
    obtain ⟨c', hc', hc0⟩ := exists_atom_free_point (ρ.map Complex.im) h4
    obtain ⟨d', hd', hd0⟩ := exists_atom_free_point (ρ.map Complex.im) h6
    have hRsub : rectSet a' b' c' d' ⊆ rectSet x₁ x₂ y₁ y₂ := by
      intro z hz
      exact ⟨⟨le_trans (le_of_lt ha'.1) hz.1.1, le_trans hz.1.2 (le_of_lt hb'.2)⟩,
             ⟨le_trans (le_of_lt hc'.1) hz.2.1, le_trans hz.2.2 (le_of_lt hd'.2)⟩⟩
    have hbdry : ρ (rectSet a' b' c' d' \ openRectSet a' b' c' d') = 0 := by
      have hsub_lines : rectSet a' b' c' d' \ openRectSet a' b' c' d' ⊆
          (Complex.re ⁻¹' {a'}) ∪ (Complex.re ⁻¹' {b'}) ∪
          (Complex.im ⁻¹' {c'}) ∪ (Complex.im ⁻¹' {d'}) := by
        rintro z ⟨⟨⟨hza1, hzb1⟩, ⟨hzc1, hzd1⟩⟩, hnot⟩
        by_cases h1' : z.re = a'
        · exact Or.inl (Or.inl (Or.inl h1'))
        · by_cases h2' : z.re = b'
          · exact Or.inl (Or.inl (Or.inr h2'))
          · by_cases h3' : z.im = c'
            · exact Or.inl (Or.inr h3')
            · refine Or.inr ?_
              by_contra h4'
              exact hnot ⟨⟨lt_of_le_of_ne hza1 (Ne.symm h1'), lt_of_le_of_ne hzb1 h2'⟩,
                          ⟨lt_of_le_of_ne hzc1 (Ne.symm h3'), lt_of_le_of_ne hzd1 h4'⟩⟩
      refine measure_mono_null hsub_lines ?_
      have hre_a : ρ (Complex.re ⁻¹' {a'}) = 0 := by
        rwa [Measure.map_apply Complex.measurable_re (measurableSet_singleton a')] at ha0
      have hre_b : ρ (Complex.re ⁻¹' {b'}) = 0 := by
        rwa [Measure.map_apply Complex.measurable_re (measurableSet_singleton b')] at hb0
      have him_c : ρ (Complex.im ⁻¹' {c'}) = 0 := by
        rwa [Measure.map_apply Complex.measurable_im (measurableSet_singleton c')] at hc0
      have him_d : ρ (Complex.im ⁻¹' {d'}) = 0 := by
        rwa [Measure.map_apply Complex.measurable_im (measurableSet_singleton d')] at hd0
      exact measure_union_null (measure_union_null (measure_union_null hre_a hre_b) him_c) him_d
    have hsub_prod : Set.Icc a' b' ×ˢ Set.Icc c' d' ⊆ Set.Icc x₁ x₂ ×ˢ Set.Icc y₁ y₂ :=
      Set.prod_mono (Set.Icc_subset_Icc (le_of_lt ha'.1) (le_of_lt hb'.2))
                    (Set.Icc_subset_Icc (le_of_lt hc'.1) (le_of_lt hd'.2))
    have hae' : F' =ᵐ[(volume : Measure ℂ).restrict (rectSet a' b' c' d')]
        (fun z => ∫ w : ℂ, (z - w)⁻¹ ∂ρ) :=
      ae_restrict_of_ae_restrict_of_subset hRsub hae
    have hzero' : ρ (openRectSet a' b' c' d') = 0 :=
      rho_vanishing_on_rect_of_ae_cauchy (by linarith [ha'.2, hb'.1]) (by linarith [hc'.2, hd'.1])
        ρ hbdry F'
        (fun x hx' y hy' => hF_diff x ⟨le_trans (le_of_lt ha'.1) hx'.1, le_trans hx'.2 (le_of_lt hb'.2)⟩
                                      y ⟨le_trans (le_of_lt hc'.1) hy'.1, le_trans hy'.2 (le_of_lt hd'.2)⟩)
        (hF_cont.mono hsub_prod) (hF'_cont.mono hsub_prod) hae'
    refine measure_mono_null ?_ hzero'
    intro z hz
    exact ⟨⟨lt_trans ha'.2 hz.1.1, lt_trans hz.1.2 hb'.1⟩,
           ⟨lt_trans hc'.2 hz.2.1, lt_trans hz.2.2 hd'.1⟩⟩
  -- Exhaust `openRectSet x₁ x₂ y₁ y₂` by a countable union of shrinking subrectangles.
  set dx := x₂ - x₁
  set dy := y₂ - y₁
  have hdx_pos : 0 < dx := sub_pos.mpr hx
  have hdy_pos : 0 < dy := sub_pos.mpr hy
  let S : ℕ → Set ℂ := fun n =>
    openRectSet (x₁ + dx / ((n : ℝ) + 3)) (x₂ - dx / ((n : ℝ) + 3))
                (y₁ + dy / ((n : ℝ) + 3)) (y₂ - dy / ((n : ℝ) + 3))
  have hcover : openRectSet x₁ x₂ y₁ y₂ ⊆ ⋃ n : ℕ, S n := by
    intro z hz
    have hm_pos : 0 < min (min (z.re - x₁) (x₂ - z.re)) (min (z.im - y₁) (y₂ - z.im)) := by
      have h1 : 0 < z.re - x₁ := sub_pos.mpr hz.1.1
      have h2 : 0 < x₂ - z.re := sub_pos.mpr hz.1.2
      have h3 : 0 < z.im - y₁ := sub_pos.mpr hz.2.1
      have h4 : 0 < y₂ - z.im := sub_pos.mpr hz.2.2
      positivity
    set m := min (min (z.re - x₁) (x₂ - z.re)) (min (z.im - y₁) (y₂ - z.im))
    obtain ⟨n, hn⟩ := exists_nat_gt (max dx dy / m)
    refine Set.mem_iUnion.mpr ⟨n, ?_⟩
    have hn3 : max dx dy / m < (n : ℝ) + 3 := by linarith
    have hdx_lt : dx / ((n : ℝ) + 3) < m := by
      rw [div_lt_iff₀ (by positivity)]
      have h1 : max dx dy < ((n : ℝ) + 3) * m := (div_lt_iff₀ hm_pos).mp hn3
      nlinarith [le_max_left dx dy]
    have hdy_lt : dy / ((n : ℝ) + 3) < m := by
      rw [div_lt_iff₀ (by positivity)]
      have h1 : max dx dy < ((n : ℝ) + 3) * m := (div_lt_iff₀ hm_pos).mp hn3
      nlinarith [le_max_right dx dy]
    have hm1 : m ≤ z.re - x₁ := le_trans (min_le_left _ _) (min_le_left _ _)
    have hm2 : m ≤ x₂ - z.re := le_trans (min_le_left _ _) (min_le_right _ _)
    have hm3 : m ≤ z.im - y₁ := le_trans (min_le_right _ _) (min_le_left _ _)
    have hm4 : m ≤ y₂ - z.im := le_trans (min_le_right _ _) (min_le_right _ _)
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  refine measure_mono_null hcover (measure_iUnion_null fun n => ?_)
  have hn3_gt : (2 : ℝ) < (n : ℝ) + 3 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hdx3 : 2 * (dx / ((n : ℝ) + 3)) < dx := by
    rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
    nlinarith
  have hdy3 : 2 * (dy / ((n : ℝ) + 3)) < dy := by
    rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
    nlinarith
  have hdxn : 0 < dx / ((n : ℝ) + 3) := by positivity
  have hdyn : 0 < dy / ((n : ℝ) + 3) := by positivity
  exact hsub_zero _ _ _ _ (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)

#print axioms rho_vanishing_on_rect_of_ae_cauchy
#print axioms rho_vanishing_on_openRect_of_ae_cauchy


/-- Continuity of the Cauchy transform `z ↦ ∫ w, (z - w)⁻¹ ∂ρ` on any open set `U ⊆ ℂ`
with `ρ U = 0` (via local Lipschitz bound on `Metric.ball z₀ r ⊂ Metric.ball z₀ (2r) ⊆ U`). -/
theorem cauchyTransform_continuousOn_of_measure_zero
    (ρ : Measure ℂ) [IsFiniteMeasure ρ] {U : Set ℂ} (hU_open : IsOpen U) (hρU : ρ U = 0) :
    ContinuousOn (fun z : ℂ => ∫ w : ℂ, (z - w)⁻¹ ∂ρ) U := by
  intro z₀ hz₀
  refine ContinuousAt.continuousWithinAt ?_
  obtain ⟨R, hR_pos, hball⟩ := Metric.isOpen_iff.mp hU_open z₀ hz₀
  set r := R / 2
  have hr_pos : 0 < r := by positivity
  have hball2 : Metric.ball z₀ (2 * r) ⊆ U := by
    simpa [r, show 2 * (R / 2) = R by ring] using hball
  have hae_notU : ∀ᵐ w ∂ρ, w ∉ U := by
    rw [ae_iff]; simpa using hρU
  -- Uniform lower bound `r ≤ ‖z - w‖` for `z ∈ Metric.ball z₀ r` and `w ∉ U`.
  have hdist_ge : ∀ z ∈ Metric.ball z₀ r, ∀ w ∉ U, r ≤ ‖z - w‖ := by
    intro z hz w hwU
    have hw_ge : 2 * r ≤ ‖w - z₀‖ := by
      by_contra hlt
      push Not at hlt
      exact hwU (hball2 (by simpa [Metric.mem_ball, Complex.dist_eq] using hlt))
    have hz_lt : ‖z - z₀‖ < r := by simpa [Metric.mem_ball, Complex.dist_eq] using hz
    have htri : ‖w - z₀‖ ≤ ‖w - z‖ + ‖z - z₀‖ := by
      have : w - z₀ = (w - z) + (z - z₀) := by ring
      rw [this]; exact norm_add_le _ _
    rw [norm_sub_rev w z] at htri
    linarith
  -- Integrability of `w ↦ (z - w)⁻¹` for every `z ∈ Metric.ball z₀ r`.
  have hint : ∀ z ∈ Metric.ball z₀ r, Integrable (fun w : ℂ => (z - w)⁻¹) ρ := by
    intro z hz
    have hmeas : Measurable (fun w : ℂ => (z - w)⁻¹) := (measurable_const.sub measurable_id).inv
    refine Integrable.mono' (integrable_const r⁻¹) hmeas.aestronglyMeasurable ?_
    filter_upwards [hae_notU] with w hw
    rw [norm_inv]
    exact inv_anti₀ hr_pos (hdist_ge z hz w hw)
  -- Lipschitz bound on `Metric.ball z₀ r`: `‖C ρ z - C ρ z₀‖ ≤ r⁻² * (ρ univ).toReal * ‖z - z₀‖`.
  set L : ℝ := r⁻¹ ^ 2 * (ρ Set.univ).toReal + 1
  have hL_pos : 0 < L := by positivity
  rw [Metric.continuousAt_iff]
  intro ε hε
  refine ⟨min r (ε / L), by positivity, fun z hz => ?_⟩
  have hz_ball : z ∈ Metric.ball z₀ r := by
    rw [Metric.mem_ball]; exact lt_of_lt_of_le hz (min_le_left _ _)
  have hz₀_ball : z₀ ∈ Metric.ball z₀ r := Metric.mem_ball_self hr_pos
  have hz_eps : ‖z - z₀‖ < ε / L := by
    rw [← Complex.dist_eq]; exact lt_of_lt_of_le hz (min_le_right _ _)
  rw [Complex.dist_eq, ← integral_sub (hint z hz_ball) (hint z₀ hz₀_ball)]
  have hbound : ‖∫ w : ℂ, ((z - w)⁻¹ - (z₀ - w)⁻¹) ∂ρ‖ ≤ (r⁻¹ ^ 2 * ‖z - z₀‖) * (ρ Set.univ).toReal := by
    calc ‖∫ w : ℂ, ((z - w)⁻¹ - (z₀ - w)⁻¹) ∂ρ‖
        ≤ ∫ w : ℂ, ‖(z - w)⁻¹ - (z₀ - w)⁻¹‖ ∂ρ := norm_integral_le_integral_norm _
      _ ≤ ∫ _w : ℂ, r⁻¹ ^ 2 * ‖z - z₀‖ ∂ρ := by
          refine integral_mono_ae ((hint z hz_ball).sub (hint z₀ hz₀_ball)).norm (integrable_const _) ?_
          filter_upwards [hae_notU] with w hw
          have h1 : r ≤ ‖z - w‖ := hdist_ge z hz_ball w hw
          have h2 : r ≤ ‖z₀ - w‖ := hdist_ge z₀ hz₀_ball w hw
          have hne1 : z - w ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le hr_pos h1)
          have hne2 : z₀ - w ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le hr_pos h2)
          rw [inv_sub_inv hne1 hne2, norm_div, norm_mul]
          have hnum : ‖(z₀ - w) - (z - w)‖ = ‖z - z₀‖ := by
            rw [show (z₀ - w) - (z - w) = -(z - z₀) by ring, norm_neg]
          rw [hnum, div_eq_mul_inv, mul_comm, mul_inv]
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
          rw [sq]
          exact mul_le_mul (inv_anti₀ hr_pos h1) (inv_anti₀ hr_pos h2) (by positivity) (by positivity)
      _ = (r⁻¹ ^ 2 * ‖z - z₀‖) * (ρ Set.univ).toReal := by
          rw [integral_const, smul_eq_mul, mul_comm, Measure.real]
  have hmul_lt : (r⁻¹ ^ 2 * ‖z - z₀‖) * (ρ Set.univ).toReal < ε := by
    have h1 : (r⁻¹ ^ 2 * ‖z - z₀‖) * (ρ Set.univ).toReal ≤ L * ‖z - z₀‖ := by
      have : (r⁻¹ ^ 2 * ‖z - z₀‖) * (ρ Set.univ).toReal = (r⁻¹ ^ 2 * (ρ Set.univ).toReal) * ‖z - z₀‖ := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    have h2 : L * ‖z - z₀‖ < ε := (lt_div_iff₀' hL_pos).mp hz_eps
    linarith
  linarith

/-- Continuity upgrade on an open set `U ⊆ ℂ`: if `f, g : ℂ → ℂ` are continuous on `U` and
`f =ᵐ[volume.restrict U] g`, then `f z = g z` for every `z ∈ U`. -/
theorem continuousOn_eq_of_ae_eq_open {U : Set ℂ} (hU : IsOpen U) {f g : ℂ → ℂ}
    (hf : ContinuousOn f U) (hg : ContinuousOn g U)
    (hae : f =ᵐ[(volume : Measure ℂ).restrict U] g) :
    ∀ z ∈ U, f z = g z := by
  intro z hz
  by_contra hne
  have hsub_ne : f z - g z ≠ 0 := sub_ne_zero.mpr hne
  have hcont_sub : ContinuousAt (fun w => f w - g w) z :=
    ((hf.sub hg).continuousAt (hU.mem_nhds hz))
  have hpos : 0 < ‖f z - g z‖ := norm_pos_iff.mpr hsub_ne
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hcont_sub (‖f z - g z‖ / 2) (by positivity)
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hU z hz
  set ε := min δ r
  have hε_pos : 0 < ε := by positivity
  have hball_sub_U : Metric.ball z ε ⊆ U :=
    Set.Subset.trans (Metric.ball_subset_ball (min_le_right _ _)) hr_sub
  have hball_ne : Metric.ball z ε ⊆ {w : ℂ | f w ≠ g w} := by
    intro w hw
    have hdw : dist w z < δ := lt_of_lt_of_le (Metric.mem_ball.mp hw) (min_le_left _ _)
    have hdiff := hδ hdw
    rw [Complex.dist_eq] at hdiff
    intro heq
    rw [heq, sub_self, zero_sub, norm_neg] at hdiff
    linarith
  have hnull : (volume : Measure ℂ) (Metric.ball z ε) = 0 := by
    have h1 : ((volume : Measure ℂ).restrict U) {w : ℂ | f w ≠ g w} = 0 := by
      simpa [Filter.EventuallyEq, ae_iff] using hae
    have h2 : ((volume : Measure ℂ).restrict U) (Metric.ball z ε) = 0 :=
      measure_mono_null hball_ne h1
    rw [Measure.restrict_apply Metric.isOpen_ball.measurableSet,
        Set.inter_eq_left.mpr hball_sub_U] at h2
    exact h2
  have hvol_pos : 0 < (volume : Measure ℂ) (Metric.ball z ε) :=
    Metric.isOpen_ball.measure_pos volume ⟨z, Metric.mem_ball_self hε_pos⟩
  exact ne_of_gt hvol_pos hnull

/-- Exact evaluation of the Cauchy integral against a finite weighted sum of Dirac measures
`∑ i ∈ B, ofReal (β i) • ∑ z ∈ Z i, dirac z`. -/
lemma integral_sum_dirac_cauchy {ι : Type*} (B : Finset ι)
    (β : ι → ℝ) (hβ : ∀ i ∈ B, 0 ≤ β i) (Z : ι → Finset ℂ) (z : ℂ) :
    (∫ w : ℂ, (z - w)⁻¹ ∂(∑ i ∈ B, ENNReal.ofReal (β i) • ∑ ζ ∈ Z i, Measure.dirac ζ)) =
      ∑ i ∈ B, (β i : ℂ) * ∑ ζ ∈ Z i, (z - ζ)⁻¹ := by
  classical
  have hfin_dirac : ∀ S : Finset ℂ, Integrable (fun w : ℂ => (z - w)⁻¹) (∑ ζ ∈ S, Measure.dirac ζ) := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | insert ζ S hζ ihS =>
      rw [Finset.sum_insert hζ]
      exact (integrable_dirac (by simp)).add_measure ihS
  have hfin_sum : ∀ (A : Finset ι), Integrable (fun w : ℂ => (z - w)⁻¹)
      (∑ j ∈ A, ENNReal.ofReal (β j) • ∑ ζ ∈ Z j, Measure.dirac ζ) := by
    intro A
    induction A using Finset.induction_on with
    | empty => simp
    | insert j A' hj ihA' =>
      rw [Finset.sum_insert hj]
      exact ((hfin_dirac (Z j)).smul_measure ENNReal.ofReal_ne_top).add_measure ihA'
  induction B using Finset.induction_on with
  | empty => simp
  | insert i B hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    have hβ_i : 0 ≤ β i := hβ i (Finset.mem_insert_self i B)
    have hβ_B : ∀ j ∈ B, 0 ≤ β j := fun j hj => hβ j (Finset.mem_insert_of_mem hj)
    have hint_i : Integrable (fun w : ℂ => (z - w)⁻¹)
        (ENNReal.ofReal (β i) • ∑ ζ ∈ Z i, Measure.dirac ζ) :=
      (hfin_dirac (Z i)).smul_measure ENNReal.ofReal_ne_top
    rw [integral_add_measure hint_i (hfin_sum B), ih hβ_B]
    congr 1
    rw [integral_smul_measure, ENNReal.toReal_ofReal hβ_i, Complex.real_smul]
    congr 1
    clear hi ih hint_i hβ_B
    induction (Z i) using Finset.induction_on with
    | empty => simp
    | insert ζ S hζ ihS =>
      rw [Finset.sum_insert hζ, Finset.sum_insert hζ,
          integral_add_measure (integrable_dirac (by simp)) (hfin_dirac S),
          integral_dirac, ihS]

/-- Theorem 4A (Complete Lemma 6.1 from 2D a.e. Cauchy Identity on a Rectangle):
Given `F' =ᵐ[volume.restrict (rectSet x₁ x₂ y₁ y₂)] (fun z => ∫ w, (z - w)⁻¹ ∂ρ)` where
`ρ = ofReal m • μ_lim + ∑_{i ∈ B} ofReal (β_i) • ∑_{ζ ∈ Z_i} δ_ζ` and `F'` is holomorphic
on `rectSet x₁ x₂ y₁ y₂` containing `[a, b] × {0}` in its interior `openRectSet x₁ x₂ y₁ y₂`,
**DERIVES** (with ZERO `hcauchy`, ZERO `hae_cauchy` on `(a, b)`, ZERO `hdisj`, ZERO `m = 0`,
ZERO `ρ(R°) = 0`, and ZERO `ρ(∂R) = 0` assumptions):
1. `ρ (openRectSet x₁ x₂ y₁ y₂) = 0`,
2. `m = 0`,
3. `∀ i ∈ B, ∀ ζ ∈ Z i, ζ ∉ openRectSet x₁ x₂ y₁ y₂` (hence disjointness from `[a, b]`),
4. `∀ x ∈ Set.Ioo a b, (F' (x : ℂ)).re = ∑ i ∈ B, β i * ∑ ζ ∈ Z i, (((x : ℂ) - ζ)⁻¹).re` (`hcauchy`),
5. `∀ x ∈ Set.Icc a b, F x = lam + ∑ i ∈ B, β i * (ℓ i + ∑ ζ ∈ Z i, Real.log ‖(x : ℂ) - ζ‖)`. -/
theorem lemma_6_1_from_ae_cauchy_on_rect {ι : Type*}
    {x₁ x₂ y₁ y₂ a b : ℝ} (hxa : x₁ < a) (hab : a < b) (hbx : b < x₂)
    (hy1 : y₁ < 0) (hy2 : 0 < y₂)
    (B : Finset ι) (β ℓ intH : ι → ℝ) (Z : ι → Finset ℂ) (lam : ℝ)
    (hβ_pos : ∀ i ∈ B, 0 < β i)
    (m : ℝ) (hm_nonneg : 0 ≤ m)
    (μ_lim : Measure ℂ) [IsFiniteMeasure μ_lim]
    (hμ_pos : 0 < μ_lim (openRectSet x₁ x₂ y₁ y₂))
    (F : ℝ → ℝ) (F' : ℂ → ℂ)
    (hF_cont_Icc : ContinuousOn F (Set.Icc a b))
    (hF_deriv_Ioo : ∀ x ∈ Set.Ioo a b, HasDerivAt F (F' (x : ℂ)).re x)
    (hF'_diff : ∀ x ∈ Set.Icc x₁ x₂, ∀ y ∈ Set.Icc y₁ y₂,
      DifferentiableAt ℂ F' ((x : ℂ) + (y : ℂ) * Complex.I))
    (hF'_cont : ContinuousOn (fun p : ℝ × ℝ => F' ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I))
      (Set.Icc x₁ x₂ ×ˢ Set.Icc y₁ y₂))
    (hF''_cont : ContinuousOn (fun p : ℝ × ℝ => deriv F' ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I))
      (Set.Icc x₁ x₂ ×ˢ Set.Icc y₁ y₂))
    (hae : F' =ᵐ[(volume : Measure ℂ).restrict (rectSet x₁ x₂ y₁ y₂)]
      (fun z : ℂ => ∫ w : ℂ, (z - w)⁻¹ ∂(ENNReal.ofReal m • μ_lim +
        ∑ i ∈ B, ENNReal.ofReal (β i) • ∑ ζ ∈ Z i, Measure.dirac ζ)))
    (hInt : ∀ c : ℝ,
      (∀ x ∈ Set.Icc a b,
        F x = c + ∑ i ∈ B, β i * (ℓ i + ∑ ζ ∈ Z i, Real.log ‖(x : ℂ) - ζ‖)) →
      lam = c + ∑ i ∈ B, β i * intH i)
    (hZero : ∀ i ∈ B, intH i = 0) :
    let ρ : Measure ℂ :=
      ENNReal.ofReal m • μ_lim + ∑ i ∈ B, ENNReal.ofReal (β i) • ∑ ζ ∈ Z i, Measure.dirac ζ
    ρ (openRectSet x₁ x₂ y₁ y₂) = 0 ∧
    m = 0 ∧
    (∀ i ∈ B, ∀ ζ ∈ Z i, ζ ∉ openRectSet x₁ x₂ y₁ y₂) ∧
    (∀ x ∈ Set.Ioo a b, (F' (x : ℂ)).re = ∑ i ∈ B, β i * ∑ ζ ∈ Z i, (((x : ℂ) - ζ)⁻¹).re) ∧
    (∀ x ∈ Set.Icc a b,
      F x = lam + ∑ i ∈ B, β i * (ℓ i + ∑ ζ ∈ Z i, Real.log ‖(x : ℂ) - ζ‖)) := by
  classical
  let ρ_disc : Measure ℂ := ∑ i ∈ B, ENNReal.ofReal (β i) • ∑ ζ ∈ Z i, Measure.dirac ζ
  let ρ : Measure ℂ := ENNReal.ofReal m • μ_lim + ρ_disc
  have hfin_disc : IsFiniteMeasure ρ_disc := by
    refine ⟨?_⟩
    dsimp only [ρ_disc]
    rw [Measure.finsetSum_apply]
    refine ENNReal.sum_lt_top.mpr fun i _ => ?_
    simp only [Measure.smul_apply, smul_eq_mul, Measure.finsetSum_apply,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply,
      Finset.sum_const, nsmul_eq_mul, mul_one]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.natCast_lt_top _)
  have hfin_ρ : IsFiniteMeasure ρ := by
    refine ⟨?_⟩
    dsimp only [ρ]
    rw [Measure.add_apply, Measure.smul_apply, smul_eq_mul]
    exact ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top μ_lim _),
      measure_lt_top ρ_disc _⟩
  -- Step 1: `ρ (openRectSet x₁ x₂ y₁ y₂) = 0` via `rho_vanishing_on_openRect_of_ae_cauchy`.
  have hρ_zero : ρ (openRectSet x₁ x₂ y₁ y₂) = 0 :=
    rho_vanishing_on_openRect_of_ae_cauchy (by linarith) (by linarith) ρ F'
      hF'_diff hF'_cont hF''_cont hae
  -- Step 2: Deduce `m = 0` and `∀ i ∈ B, ∀ ζ ∈ Z i, ζ ∉ openRectSet x₁ x₂ y₁ y₂`.
  have hm_zero : m = 0 := by
    have hle : ENNReal.ofReal m * μ_lim (openRectSet x₁ x₂ y₁ y₂) ≤ 0 := by
      calc ENNReal.ofReal m * μ_lim (openRectSet x₁ x₂ y₁ y₂)
          ≤ ρ (openRectSet x₁ x₂ y₁ y₂) := by
            dsimp only [ρ]; rw [Measure.add_apply, Measure.smul_apply, smul_eq_mul]; exact le_self_add
        _ = 0 := hρ_zero
    have heq0 : ENNReal.ofReal m * μ_lim (openRectSet x₁ x₂ y₁ y₂) = 0 := le_antisymm hle zero_le
    have hofm0 : ENNReal.ofReal m = 0 := (mul_eq_zero.mp heq0).resolve_right (ne_of_gt hμ_pos)
    exact le_antisymm (ENNReal.ofReal_eq_zero.mp hofm0) hm_nonneg
  have hZ_out : ∀ i ∈ B, ∀ ζ ∈ Z i, ζ ∉ openRectSet x₁ x₂ y₁ y₂ := by
    intro i hi ζ hζ hmem
    have hle : ENNReal.ofReal (β i) ≤ ρ (openRectSet x₁ x₂ y₁ y₂) := by
      have hdirac_le : Measure.dirac ζ (openRectSet x₁ x₂ y₁ y₂) ≤
          (∑ η ∈ Z i, Measure.dirac η) (openRectSet x₁ x₂ y₁ y₂) := by
        rw [Measure.finsetSum_apply]
        exact Finset.single_le_sum (f := fun η => Measure.dirac η (openRectSet x₁ x₂ y₁ y₂)) (fun _ _ => zero_le) hζ
      have hterm_le : (ENNReal.ofReal (β i) • ∑ η ∈ Z i, Measure.dirac η) (openRectSet x₁ x₂ y₁ y₂) ≤
          ρ_disc (openRectSet x₁ x₂ y₁ y₂) := by
        dsimp only [ρ_disc]
        rw [Measure.finsetSum_apply]
        exact Finset.single_le_sum (f := fun j => (ENNReal.ofReal (β j) • ∑ ζ ∈ Z j, Measure.dirac ζ) (openRectSet x₁ x₂ y₁ y₂)) (fun _ _ => zero_le) hi
      calc ENNReal.ofReal (β i)
          = ENNReal.ofReal (β i) * Measure.dirac ζ (openRectSet x₁ x₂ y₁ y₂) := by
            rw [Measure.dirac_apply' _ (measurableSet_openRectSet _ _ _ _), Set.indicator_of_mem hmem,
                Pi.one_apply, mul_one]
        _ ≤ ENNReal.ofReal (β i) * (∑ η ∈ Z i, Measure.dirac η) (openRectSet x₁ x₂ y₁ y₂) :=
            mul_le_mul_of_nonneg_left hdirac_le zero_le
        _ = (ENNReal.ofReal (β i) • ∑ η ∈ Z i, Measure.dirac η) (openRectSet x₁ x₂ y₁ y₂) := by
            rw [Measure.smul_apply, smul_eq_mul]
        _ ≤ ρ_disc (openRectSet x₁ x₂ y₁ y₂) := hterm_le
        _ ≤ ρ (openRectSet x₁ x₂ y₁ y₂) := by
            dsimp only [ρ]; rw [Measure.add_apply]; exact le_add_self
    rw [hρ_zero] at hle
    have hβ0 : β i ≤ 0 := ENNReal.ofReal_eq_zero.mp (le_antisymm hle zero_le)
    linarith [hβ_pos i hi]
  -- Step 3: Upgrade `F' =ᵐ C_ρ` to everywhere on `openRectSet x₁ x₂ y₁ y₂`, then derive `hcauchy`!
  have hF'_cont_U : ContinuousOn F' (openRectSet x₁ x₂ y₁ y₂) := by
    have hcomp : F' = (fun p : ℝ × ℝ => F' ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I)) ∘
        (fun z : ℂ => (z.re, z.im)) := by
      ext z; simp [Complex.re_add_im]
    rw [hcomp]
    refine hF'_cont.comp (Complex.continuous_re.prodMk Complex.continuous_im).continuousOn ?_
    intro z hz; exact ⟨⟨le_of_lt hz.1.1, le_of_lt hz.1.2⟩, ⟨le_of_lt hz.2.1, le_of_lt hz.2.2⟩⟩
  have hCρ_cont_U : ContinuousOn (fun z : ℂ => ∫ w : ℂ, (z - w)⁻¹ ∂ρ) (openRectSet x₁ x₂ y₁ y₂) :=
    cauchyTransform_continuousOn_of_measure_zero ρ (isOpen_openRectSet _ _ _ _) hρ_zero
  have hae_U : F' =ᵐ[(volume : Measure ℂ).restrict (openRectSet x₁ x₂ y₁ y₂)]
      (fun z : ℂ => ∫ w : ℂ, (z - w)⁻¹ ∂ρ) := by
    refine ae_restrict_of_ae_restrict_of_subset ?_ hae
    intro z hz; exact ⟨⟨le_of_lt hz.1.1, le_of_lt hz.1.2⟩, ⟨le_of_lt hz.2.1, le_of_lt hz.2.2⟩⟩
  have heverywhere_U : ∀ z ∈ openRectSet x₁ x₂ y₁ y₂, F' z = ∫ w : ℂ, (z - w)⁻¹ ∂ρ :=
    continuousOn_eq_of_ae_eq_open (isOpen_openRectSet _ _ _ _) hF'_cont_U hCρ_cont_U hae_U
  have hρ_eq_disc : ρ = ρ_disc := by
    dsimp only [ρ]; rw [hm_zero, ENNReal.ofReal_zero, zero_smul, zero_add]
  have hcauchy : ∀ x ∈ Set.Ioo a b,
      (F' (x : ℂ)).re = ∑ i ∈ B, β i * ∑ ζ ∈ Z i, (((x : ℂ) - ζ)⁻¹).re := by
    intro x hx
    have hxU : (x : ℂ) ∈ openRectSet x₁ x₂ y₁ y₂ := by
      refine ⟨⟨by simp; linarith [hx.1], by simp; linarith [hx.2]⟩, ⟨by simp; linarith, by simp; linarith⟩⟩
    have hEq := heverywhere_U (x : ℂ) hxU
    rw [hEq, hρ_eq_disc]
    rw [integral_sum_dirac_cauchy B β (fun i hi => le_of_lt (hβ_pos i hi)) Z (x : ℂ)]
    simp [Complex.re_sum, Complex.mul_re]
  -- Step 4: Derive `F = lam + ∑_{i ∈ B} β_i H_i` via `HolomorphicObstruction.exposed_face_from_cauchy_identity`.
  have hdisj : ∀ i ∈ B, ∀ ζ ∈ Z i, ∀ x ∈ Set.Icc a b, (x : ℂ) ≠ ζ := by
    intro i hi ζ hζ x hx heq
    apply hZ_out i hi ζ hζ
    rw [← heq]
    exact ⟨⟨by simp; linarith [hx.1], by simp; linarith [hx.2]⟩, ⟨by simp; linarith, by simp; linarith⟩⟩
  have hF_eq := HolomorphicObstruction.exposed_face_from_cauchy_identity B (le_of_lt hab)
    F (fun x => (F' (x : ℂ)).re) β ℓ intH Z hF_cont_Icc hF_deriv_Ioo hdisj hcauchy hInt hZero
  exact ⟨hρ_zero, hm_zero, hZ_out, hcauchy, hF_eq⟩

/-- Theorem 4B (Complete Lemma 6.1 from `χ_h` `L¹(R)` Convergence — Full Analytic Pipeline):
Chains `cauchy_L1_limit_ae_eq` (Part 1: planar `χ_h` `L¹` convergence) directly into
`lemma_6_1_from_ae_cauchy_on_rect` (Part 2–3: rectangular Cauchy–Pompeiu + support vanishing +
`hcauchy` derivation + exposed-face identity). -/
theorem lemma_6_1_from_L1_convergence {ι : Type*}
    {x₁ x₂ y₁ y₂ a b : ℝ} (hxa : x₁ < a) (hab : a < b) (hbx : b < x₂)
    (hy1 : y₁ < 0) (hy2 : 0 < y₂)
    (B : Finset ι) (β ℓ intH : ι → ℝ) (Z : ι → Finset ℂ) (lam : ℝ)
    (hβ_pos : ∀ i ∈ B, 0 < β i)
    (m : ℝ) (hm_nonneg : 0 ≤ m)
    (μ_lim : Measure ℂ) [IsFiniteMeasure μ_lim]
    (hμ_pos : 0 < μ_lim (openRectSet x₁ x₂ y₁ y₂))
    (ρ_seq : ℕ → Measure ℂ) [∀ k, SFinite (ρ_seq k)]
    {M : ℝ} (hM : 0 ≤ M)
    (hρ_seq_mass : ∀ k, ρ_seq k Set.univ ≤ ENNReal.ofReal M)
    (F : ℝ → ℝ) (F' : ℂ → ℂ)
    (C_ρ_seq : ℕ → ℂ → ℂ) (C_h_ρ : ℝ → ℂ → ℂ) (C_h_ρ_seq : ℝ → ℕ → ℂ → ℂ)
    (hF_cont_Icc : ContinuousOn F (Set.Icc a b))
    (hF_deriv_Ioo : ∀ x ∈ Set.Ioo a b, HasDerivAt F (F' (x : ℂ)).re x)
    (hF'_diff : ∀ x ∈ Set.Icc x₁ x₂, ∀ y ∈ Set.Icc y₁ y₂,
      DifferentiableAt ℂ F' ((x : ℂ) + (y : ℂ) * Complex.I))
    (hF'_cont : ContinuousOn (fun p : ℝ × ℝ => F' ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I))
      (Set.Icc x₁ x₂ ×ˢ Set.Icc y₁ y₂))
    (hF''_cont : ContinuousOn (fun p : ℝ × ℝ => deriv F' ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I))
      (Set.Icc x₁ x₂ ×ˢ Set.Icc y₁ y₂))
    (hmeas_F : Measurable F')
    (hmeas_C : Measurable (fun z : ℂ => ∫ w : ℂ, (z - w)⁻¹ ∂(ENNReal.ofReal m • μ_lim +
      ∑ i ∈ B, ENNReal.ofReal (β i) • ∑ ζ ∈ Z i, Measure.dirac ζ)))
    (hmeas_seq : ∀ k, Measurable (C_ρ_seq k))
    (hmeas_chi : ∀ h, Measurable (C_h_ρ h))
    (hmeas_chi_seq : ∀ h k, Measurable (C_h_ρ_seq h k))
    (hpt_ρ : ∀ h > 0, ∀ᵐ z ∂((volume : Measure ℂ).restrict (rectSet x₁ x₂ y₁ y₂)),
      ENNReal.ofReal ‖(∫ w : ℂ, (z - w)⁻¹ ∂(ENNReal.ofReal m • μ_lim +
        ∑ i ∈ B, ENNReal.ofReal (β i) • ∑ ζ ∈ Z i, Measure.dirac ζ)) - C_h_ρ h z‖ ≤
      ∫⁻ w : ℂ, ENNReal.ofReal ‖HolomorphicObstruction.chi h (z - w) - (z - w)⁻¹‖
        ∂(ENNReal.ofReal m • μ_lim + ∑ i ∈ B, ENNReal.ofReal (β i) • ∑ ζ ∈ Z i, Measure.dirac ζ))
    (hpt_seq : ∀ h > 0, ∀ k, ∀ᵐ z ∂((volume : Measure ℂ).restrict (rectSet x₁ x₂ y₁ y₂)),
      ENNReal.ofReal ‖C_ρ_seq k z - C_h_ρ_seq h k z‖ ≤
      ∫⁻ w : ℂ, ENNReal.ofReal ‖HolomorphicObstruction.chi h (z - w) - (z - w)⁻¹‖ ∂(ρ_seq k))
    (hchi_conv : ∀ h > 0, ∀ ε > 0, ∃ N : ℕ, ∀ k ≥ N,
      ∫⁻ z in rectSet x₁ x₂ y₁ y₂, ENNReal.ofReal ‖C_h_ρ_seq h k z - C_h_ρ h z‖
        ∂(volume : Measure ℂ) ≤ ENNReal.ofReal ε)
    (hF_conv : ∀ ε > 0, ∃ N : ℕ, ∀ k ≥ N,
      ∫⁻ z in rectSet x₁ x₂ y₁ y₂, ENNReal.ofReal ‖F' z - C_ρ_seq k z‖
        ∂(volume : Measure ℂ) ≤ ENNReal.ofReal ε)
    (hInt : ∀ c : ℝ,
      (∀ x ∈ Set.Icc a b,
        F x = c + ∑ i ∈ B, β i * (ℓ i + ∑ ζ ∈ Z i, Real.log ‖(x : ℂ) - ζ‖)) →
      lam = c + ∑ i ∈ B, β i * intH i)
    (hZero : ∀ i ∈ B, intH i = 0) :
    let ρ : Measure ℂ :=
      ENNReal.ofReal m • μ_lim + ∑ i ∈ B, ENNReal.ofReal (β i) • ∑ ζ ∈ Z i, Measure.dirac ζ
    ρ (openRectSet x₁ x₂ y₁ y₂) = 0 ∧
    m = 0 ∧
    (∀ i ∈ B, ∀ ζ ∈ Z i, ζ ∉ openRectSet x₁ x₂ y₁ y₂) ∧
    (∀ x ∈ Set.Ioo a b, (F' (x : ℂ)).re = ∑ i ∈ B, β i * ∑ ζ ∈ Z i, (((x : ℂ) - ζ)⁻¹).re) ∧
    (∀ x ∈ Set.Icc a b,
      F x = lam + ∑ i ∈ B, β i * (ℓ i + ∑ ζ ∈ Z i, Real.log ‖(x : ℂ) - ζ‖)) := by
  classical
  let ρ_disc : Measure ℂ := ∑ i ∈ B, ENNReal.ofReal (β i) • ∑ ζ ∈ Z i, Measure.dirac ζ
  let ρ : Measure ℂ := ENNReal.ofReal m • μ_lim + ρ_disc
  have hfin_disc : IsFiniteMeasure ρ_disc := by
    refine ⟨?_⟩
    dsimp only [ρ_disc]
    rw [Measure.finsetSum_apply]
    refine ENNReal.sum_lt_top.mpr fun i _ => ?_
    simp only [Measure.smul_apply, smul_eq_mul, Measure.finsetSum_apply,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply,
      Finset.sum_const, nsmul_eq_mul, mul_one]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.natCast_lt_top _)
  have hfin_ρ : IsFiniteMeasure ρ := by
    refine ⟨?_⟩
    dsimp only [ρ]
    rw [Measure.add_apply, Measure.smul_apply, smul_eq_mul]
    exact ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top μ_lim _),
      measure_lt_top ρ_disc _⟩
  set M_tot : ℝ := max M ((ρ Set.univ).toReal)
  have hM_tot : 0 ≤ M_tot := le_trans hM (le_max_left _ _)
  have hρ_mass : ρ Set.univ ≤ ENNReal.ofReal M_tot := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top ρ Set.univ)]
    exact ENNReal.ofReal_le_ofReal (le_max_right _ _)
  have hρ_seq_mass' : ∀ k, ρ_seq k Set.univ ≤ ENNReal.ofReal M_tot := fun k =>
    le_trans (hρ_seq_mass k) (ENNReal.ofReal_le_ofReal (le_max_left _ _))
  have hae : F' =ᵐ[(volume : Measure ℂ).restrict (rectSet x₁ x₂ y₁ y₂)] (fun z : ℂ => ∫ w : ℂ, (z - w)⁻¹ ∂ρ) :=
    cauchy_L1_limit_ae_eq (measurableSet_rectSet x₁ x₂ y₁ y₂) ρ_seq ρ hM_tot
      hρ_seq_mass' hρ_mass F' (fun z => ∫ w : ℂ, (z - w)⁻¹ ∂ρ) C_ρ_seq C_h_ρ C_h_ρ_seq
      hmeas_F hmeas_C hmeas_seq hmeas_chi hmeas_chi_seq hpt_ρ hpt_seq hchi_conv hF_conv
  exact lemma_6_1_from_ae_cauchy_on_rect hxa hab hbx hy1 hy2 B β ℓ intH Z lam hβ_pos
    m hm_nonneg μ_lim hμ_pos F F' hF_cont_Icc hF_deriv_Ioo hF'_diff hF'_cont hF''_cont
    hae hInt hZero

#print axioms cauchyTransform_continuousOn_of_measure_zero
#print axioms continuousOn_eq_of_ae_eq_open
#print axioms lemma_6_1_from_ae_cauchy_on_rect
#print axioms lemma_6_1_from_L1_convergence

end Lemma61CauchyPompeiu
