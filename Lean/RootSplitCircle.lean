import RootSplitLimit
import TraceCircleMeasure

/-! Tests on actual circle averages, including coincident or intersecting
circles. No compact support of the centers is assumed. -/
noncomputable section
open MeasureTheory Filter Finset Real LogKernel TraceCircleMeasure
open scoped Topology Classical ENNReal

namespace RootSplit.Circle

theorem coord_lip (i : Fin 6) (x y : ℂ) :
    |v i x - v i y| ≤ 2*‖x-y‖ := by
  have hh : (v i x - v i y)^2 ≤ ∑ j, (v j x - v j y)^2 :=
    single_le_sum (f:=fun j => (v j x - v j y)^2) (fun _ _ => sq_nonneg _) (mem_univ i)
  have hs : (∑ j, (v j x - v j y)^2) = K x x + K y y - 2*K x y := by
    rw [gram,gram,gram,Finset.mul_sum,← sum_add_distrib,← sum_sub_distrib]
    exact sum_congr rfl (fun i _ => by ring)
  rw [hs,K,K,K,sub_self,sub_self,norm_zero,zero_pow (by decide : 2 ≠ 0),zero_div,zero_div] at hh
  have hden : 1 ≤ d x * d y := one_le_mul_of_one_le_of_one_le
    (le_add_of_nonneg_right (sq_nonneg _)) (le_add_of_nonneg_right (sq_nonneg _))
  have hdiv := div_le_self (sq_nonneg ‖x-y‖) hden
  nlinarith [sq_abs (v i x - v i y),norm_nonneg (x-y), abs_nonneg (v i x - v i y)]

lemma mon_bound {k : ℕ} (w : Fin k → Fin 6) (x : ℂ) : |mon w x| ≤ 1 := by
  rw [mon,Finset.abs_prod]
  exact prod_le_one (fun _ _ => abs_nonneg _) (fun _ _ => v_bound _ _)

theorem mon_lip {k : ℕ} (w : Fin k → Fin 6) (x y : ℂ) :
    |mon w x - mon w y| ≤ (2*k:ℝ) * ‖x-y‖ := by
  induction k with
  | zero => simp [mon]
  | succ k ih =>
    let w' : Fin k → Fin 6 := fun j => w j.succ
    have he (z : ℂ) : mon w z = v (w 0) z * mon w' z := Fin.prod_univ_succ _
    rw [he,he]
    have h1 := mul_le_mul (coord_lip (w 0) x y) (mon_bound w' x)
      (abs_nonneg _) (by positivity)
    have h2 := mul_le_mul (v_bound (w 0) y) (ih w')
      (abs_nonneg _) zero_le_one
    calc
      _ = |(v (w 0) x - v (w 0) y) * mon w' x +
            v (w 0) y * (mon w' x - mon w' y)| := by congr 1; ring
      _ ≤ _ := by
        apply (abs_add_le _ _).trans
        rw [abs_mul,abs_mul]
        push_cast
        linarith

theorem on_circle (z : ℂ) {r : ℝ} (hr : 0 ≤ r) :
    ∀ᵐ x ∂ω z r, ‖x-z‖ = r := by
  have hm : MeasurableSet {x : ℂ | ¬ ‖x-z‖ = r} :=
    (measurableSet_eq_fun (f:=fun x : ℂ => ‖x-z‖) (g:=fun _ => r)
      (by fun_prop) measurable_const).compl
  rw [ae_iff,ω,Measure.smul_apply,
    Measure.map_apply (continuous_circleMap _ _).measurable hm]
  have hem : circleMap z r ⁻¹' {x : ℂ | ¬ ‖x-z‖ = r} = ∅ := by
    ext t
    simp [hr]
  rw [hem,measure_empty,smul_zero]

theorem circle_test {k : ℕ} (w : Fin k → Fin 6) (z : ℂ) {r : ℝ} (hr : 0 ≤ r) :
    |(∫ x, mon w x ∂ω z r) - mon w z| ≤ (2*k:ℝ) * r := by
  have h := norm_integral_le_of_norm_le_const (μ:=ω z r)
    (f:=fun x => mon w x - mon w z) (C:=(2*k:ℝ)*r) (by
      filter_upwards [on_circle z hr] with x hx
      rw [Real.norm_eq_abs,← hx]
      exact mon_lip w x z)
  rw [integral_sub (mon_int _ _) (integrable_const _),integral_const,probReal_univ,
    one_smul,mul_one,Real.norm_eq_abs] at h
  exact h

variable {ι : Type*}

def centers (S : ι → Finset ℂ) (i : ι) : FiniteMeasure ℂ :=
  ⟨∑ z ∈ S i, Measure.dirac z, by
    constructor
    simp [Measure.finsetSum_apply]⟩

def circles (S : ι → Finset ℂ) (r : ℝ) (i : ι) : FiniteMeasure ℂ :=
  ⟨∑ z ∈ S i, ω z r, by
    constructor
    simp [Measure.finsetSum_apply]⟩

lemma centers_degree (S : ι → Finset ℂ) (i : ι) :
    degree (centers S) i = ((S i).card:ℝ) := by
  simp [degree,centers,measureReal_def,Measure.finsetSum_apply]

lemma same_degree (S : ι → Finset ℂ) (r : ℝ) :
    degree (circles S r) = degree (centers S) := by
  funext i
  simp [degree,centers,circles,measureReal_def,Measure.finsetSum_apply]

theorem block_test {k : ℕ} (w : Fin k → Fin 6) (S : ι → Finset ℂ)
    (i : ι) {r : ℝ} (hr : 0 ≤ r) :
    |(∫ x, mon w x ∂(circles S r i : Measure ℂ)) -
      (∫ x, mon w x ∂(centers S i : Measure ℂ))| ≤ (2*k:ℝ) * r * degree (centers S) i := by
  rw [centers_degree]
  change |(∫ x, mon w x ∂∑ z ∈ S i, ω z r) -
          (∫ x, mon w x ∂∑ z ∈ S i, Measure.dirac z)| ≤ _
  rw [integral_finsetSum_measure (fun _ _ => mon_int _ _),
      integral_finsetSum_measure (fun _ _ => mon_int _ _),← sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _z ∈ S i, (2*k:ℝ)*r := by
      refine sum_le_sum fun z _ => ?_
      rw [integral_dirac]
      exact circle_test w z hr
    _ = _ := by rw [sum_const,nsmul_eq_mul,mul_comm]


variable {S : ι → Finset ℂ} {a : ℕ → ι → ℝ} {β H : ι → ℝ} {C : ℝ}

private theorem root_mon {k : ℕ} (w : Fin k → Fin 6) (Z : ι → FiniteMeasure ℂ)
    (c : ι → ℝ) (hc : ∀ i, 0 ≤ c i) (hs : Summable fun i => c i * degree Z i) :
    (∫ x, mon w x ∂roots Z c) = ∑' i, c i * ∫ x, mon w x ∂(Z i : Measure ℂ) := by
  have := roots_finite hc hs
  have hi := mon_int (roots Z c) w
  unfold roots at hi ⊢
  rw [integral_sum_measure hi]
  refine tsum_congr ?_
  intro i
  rw [integral_smul_measure, ENNReal.toReal_ofReal (hc i),smul_eq_mul]

private theorem root_mon_sum {k : ℕ} (w : Fin k → Fin 6) (Z : ι → FiniteMeasure ℂ)
    (c : ι → ℝ) (hc : ∀ i, 0 ≤ c i) (hs : Summable fun i => c i * degree Z i) :
    Summable (fun i => c i * ∫ x, mon w x ∂(Z i : Measure ℂ)) := by
  apply hs.of_norm_bounded
  intro i
  have h := norm_integral_le_of_norm_le_const (μ:=(Z i : Measure ℂ)) (f:=mon w)
    (C:=1) (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact mon_bound w x)
  rw [one_mul] at h
  rw [norm_mul,Real.norm_of_nonneg (hc i)]
  exact mul_le_mul_of_nonneg_left h (hc i)

def radius (a : ℕ → ι → ℝ) (β : ι → ℝ) (n : ℕ) := (cutoff a β n)^2

lemma radius_pos (a : ℕ → ι → ℝ) (β : ι → ℝ) (n : ℕ) : 0 < radius a β n :=
  sq_pos_of_pos (exp_pos _)

def smoothed (S : ι → Finset ℂ) (a : ℕ → ι → ℝ) (β : ι → ℝ) (n : ℕ) : Measure ℂ :=
  roots (circles S (radius a β n)) (rest a β n)

instance smoothed_atomless (S : ι → Finset ℂ) (a : ℕ → ι → ℝ) (β : ι → ℝ) (n : ℕ) :
    NullSingletonClass (smoothed S a β n) := by
  constructor
  intro x
  rw [smoothed,roots,Measure.sum_apply _ (measurableSet_singleton x)]
  trans ∑' _i : ι, (0:ℝ≥0∞)
  swap
  · simp
  apply tsum_congr
  intro i
  rw [Measure.smul_apply]
  change _ • (∑ z ∈ S i, ω z (radius a β n)) {x} = 0
  rw [Measure.finsetSum_apply]
  have h (z : ℂ) : ω z (radius a β n) {x} = 0 := by
    have := no_atom z (radius_pos a β n)
    exact measure_singleton x
  simp only [h,sum_const_zero,smul_zero]

variable (B : Budget a β (degree (centers S)) H C)
include B

theorem circle_summable (n : ℕ) : Summable (fun i =>
    rest a β n i * degree (circles S (radius a β n)) i) := by
  rw [same_degree]
  exact B.rest_summable n

theorem smoothed_finite (n : ℕ) : IsFiniteMeasure (smoothed S a β n) :=
  roots_finite (B.rest_nonneg n) (circle_summable B n)

theorem smoothed_test {k : ℕ} (w : Fin k → Fin 6) (n : ℕ) :
    |(∫ x, mon w x ∂smoothed S a β n) - (∫ x, mon w x ∂(B.remainder n : Measure ℂ))| ≤
      (2*k:ℝ) * radius a β n * B.massAt n := by
  let r := radius a β n
  let c := rest a β n
  change |(∫ x, mon w x ∂roots (circles S r) c) - (∫ x, mon w x ∂roots (centers S) c)| ≤ _
  rw [root_mon w _ _ (B.rest_nonneg n) (circle_summable B n),
    root_mon w _ _ (B.rest_nonneg n) (B.rest_summable n)]
  have h1 := root_mon_sum w _ _ (B.rest_nonneg n) (circle_summable B n)
  have h2 := root_mon_sum w _ _ (B.rest_nonneg n) (B.rest_summable n)
  rw [← h1.tsum_sub h2,← Real.norm_eq_abs, B.massAt_eq,← tsum_mul_left]
  refine (norm_tsum_le_tsum_norm (h1.sub h2).norm).trans ?_
  apply Summable.tsum_le_tsum _ (h1.sub h2).norm ((B.rest_summable n).mul_left _)
  intro i
  rw [← mul_sub,Real.norm_eq_abs,abs_mul,abs_of_nonneg (B.rest_nonneg n i)]
  refine (mul_le_mul_of_nonneg_left
    (block_test w S i (radius_pos a β n).le) (B.rest_nonneg n i)).trans ?_
  exact le_of_eq (by ring)

theorem blur_real_circles {ρ : FiniteMeasure ℂ} (hρ : Tendsto B.whole atTop (𝓝 ρ)) :
    Blur (smoothed S a β) B.remainder := by
  intro k w
  have hu := ((B.cutoff_limit.pow 2).const_mul (2*k:ℝ)).mul (B.massAt_limit hρ)
  rw [zero_pow (by decide : 2 ≠ 0),mul_zero,zero_mul] at hu
  exact squeeze_zero_norm (fun n => by rw [Real.norm_eq_abs]; exact smoothed_test B w n) hu

#print axioms mon_lip
#print axioms block_test
#print axioms blur_real_circles

/-- Formula (9) for finite configurations, with actual normalized
arclength on each radius-(cutoff)^2 circle. No convergence assumption
on the smoothed measures, or even on their individual moments, is needed.
The logarithmic hypotheses below are the mixed-potential bound (7),
the energy estimate (8), and regularity of the two measures in the gap. -/
theorem decomposition_circles
    {ρ : FiniteMeasure ℂ} (hρ : Tendsto B.whole atTop (𝓝 ρ))
    (μ : Measure ℂ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (hE : 0 ≤ energy μ μ)
    (hr : ∀ n, RegularPair (scale (B.massAt n) μ) (smoothed S a β n))
    {δ T : ℕ → ℝ} {L : ℝ}
    (hδ : Tendsto δ atTop (𝓝 0))
    (h7 : ∀ n, T n ≤ δ n + L * cutoff a β n)
    (h8 : ∀ n, gap (scale (B.massAt n) μ) (smoothed S a β n) +
       (B.massAt n)^2 * energy μ μ ≤ 2 * B.massAt n * T n +
       2 * time a β n * diagonalCost a β (centers S) n) :
    0 ≤ B.residualMass ρ ∧
    (ρ : Measure ℂ) = (Measure.sum fun i => ENNReal.ofReal (β i) •
      ∑ z ∈ S i, Measure.dirac z) + ENNReal.ofReal (B.residualMass ρ) • μ ∧
    B.residualMass ρ * energy μ μ = 0 := by
  have hs : ∀ n, IsFiniteMeasure (smoothed S a β n) := smoothed_finite B
  exact B.root_decomposition hρ
    (show Budget.Smoothed B μ (energy μ μ) (smoothed S a β) δ T L from
       ⟨hr,blur_real_circles B hρ,hE,hδ,h7,h8⟩)

#print axioms smoothed_atomless
#print axioms decomposition_circles

end RootSplit.Circle

