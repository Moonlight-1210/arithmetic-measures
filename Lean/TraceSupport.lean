import TraceArcsine
import Mathlib.MeasureTheory.Measure.Support
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
Quantitative exclusion near the roots of exceptional polynomials.
The main measure estimate also applies to non-minimizing probabilities.
Arbitrarily sharp finite ordinary dual inequalities remain an explicit premise.
-/
noncomputable section
open MeasureTheory Real Filter TraceRoots TracePoisson TraceMajorant TraceArcsine
open TraceExceptions
open scoped Classical
namespace TraceSupport

variable {A : Finset P} {a : P → ℝ} {b L H : ℝ} {R : P} {z : ℂ}

def C := symConst M₀

lemma C_nn : 0 ≤ C := by
  apply symConst_nonneg
  have ht : 0 < 8 / log 2 := by positivity
  unfold M₀
  linarith

def coeff (L H : ℝ) (R : P) := (L-mean R)/(4*log (H/(L-mean R)))

lemma coeff_pos (hH : L < H) (hr : Target R) (ht : mean R < L) :
    0 < coeff L H R := by
  have hm := mean_nn hr
  have h₁ : 0 < L-mean R := by linarith
  have h₂ := Real.log_pos ((one_lt_div h₁).mpr (show L-mean R < H by linarith))
  exact div_pos h₁ (mul_pos (by norm_num) h₂)

/-- A dual whose constant is close to optimal charges the target polynomial. -/
lemma forced_coefficient (hH : L < H) (hc : 4*C ≤ H)
    (hr : Target R) (ht : mean R < L) (ho : Ordinary A a b)
    (hs : ∀ r : P, Target r → ∀ p ∈ A, r ≠ p → ¬ r ∣ p)
    (hb : (3*L+mean R)/4 ≤ b) :
    R ∈ A ∧ coeff L H R ≤ a R := by
  have hmin : Minorant A a b C :=
    minorant_of_truncation ho.nonneg ho.nonzero ho.simple hs
      (fun x y hx hy _ => pointwise (major ho) x y hx hy)
  have hm := mean_nn hr
  have hpos : 0 < H := by linarith
  obtain ⟨hy,hy'⟩ := ratio_bounds hH hr ht
  have he := target_bound hmin hr hy hy'.le
  rw [one_div,inv_div] at he
  have hmul := mul_le_mul_of_nonneg_right hc hy.le
  rw [show 4*C*((L-mean R)/H) = 4*(C*((L-mean R)/H)) by ring,
    mul_div_cancel₀ _ hpos.ne'] at hmul
  have h₁ : 0 < L-mean R := by linarith
  have h₂ := Real.log_pos ((one_lt_div h₁).mpr (show L-mean R < H by linarith))
  by_cases hi : R ∈ A
  · rw [if_pos hi] at he
    refine ⟨hi, (div_le_iff₀ (mul_pos (by norm_num) h₂)).mpr ?_⟩
    linarith
  rw [if_neg hi] at he
  exfalso
  linarith

lemma log_gain {p : P} (hp : p ≠ 0) (hn : (p.aroots ℂ).Nodup)
    {x : ℂ} (he : Polynomial.aeval x p ≠ 0) (hz : z ∈ p.aroots ℂ)
    {y : ℝ} (hd : ‖x-z‖ < y^2/4) :
    1 ≤ truncated p x y - log ‖Polynomial.aeval x p‖ := by
  have hne : x ∉ rootsOf p := fun h =>
    he (Polynomial.mem_aroots.mp (by simpa [rootsOf] using h : x ∈ p.aroots ℂ)).2
  have hpos (w : ℂ) (hw : w ∈ rootsOf p) : 0 < ‖x-w‖ :=
    norm_pos_iff.mpr (sub_ne_zero.mpr (fun e => hne (e.symm ▸ hw)))
  have hi : z ∈ rootsOf p := by simpa [rootsOf] using hz
  unfold truncated
  rw [(TraceRoots.log_eval hp hn _ hne).2,add_sub_add_left_eq_sub,← Finset.sum_sub_distrib]
  refine le_trans ?_ (Finset.single_le_sum
    (f:=fun w => log (max (y^2) ‖x-w‖) - log ‖x-w‖)
    (fun w hw => sub_nonneg.mpr (Real.log_le_log (hpos w hw) (le_max_right _ _))) hi)
  have hu : 4*‖x-z‖ ≤ max (y^2) ‖x-z‖ := le_trans (by linarith) (le_max_left _ _)
  have hg := Real.log_le_log (mul_pos (by norm_num) (hpos z hi)) hu
  rw [Real.log_mul (by norm_num) (hpos z hi).ne',show (4:ℝ) = 2^2 by norm_num,
    Real.log_pow] at hg
  norm_num at hg
  have h₂ := Real.one_sub_inv_le_log_of_pos (show (0:ℝ) < 2 by norm_num)
  linarith

def radius (L H : ℝ) (R : P) := (coeff L H R/(2*(C+1)))^2/4

lemma radius_eq : radius L H R =
    ((L-mean R)/log (H/(L-mean R)))^2/(256*(C+1)^2) := by
  unfold radius coeff
  simp only [div_eq_mul_inv,mul_inv,← inv_pow]
  ring

lemma slack_local (ho : Ordinary A a b)
    (hi : R ∈ A) (hγ : coeff L H R ≤ a R) (hpos : 0 < coeff L H R)
    (hz : z ∈ R.aroots ℂ) {x : ℝ} (hx : 0 ≤ x) (he : regular A x)
    (hd : ‖(x:ℂ)-z‖ < radius L H R) :
    coeff L H R/2 ≤ x - dual A a b x := by
  let y := coeff L H R/(2*(C+1))
  have h₂ : 0 < 2*(C+1) := by linarith [C_nn]
  have hy : 0 < y := div_pos hpos h₂
  have hc : 2*(C+1)*y = coeff L H R := mul_div_cancel₀ _ h₂.ne'
  have hp : b + (∑ p ∈ A, a p * truncated p x y) ≤ x + C*y :=
    pointwise (major ho) x y hx hy
  have hgain : coeff L H R ≤
      ∑ p ∈ A, a p * (truncated p x y - log ‖Polynomial.aeval (x:ℂ) p‖) := by
    apply le_trans _ (Finset.single_le_sum _ hi)
    · exact hγ.trans (le_mul_of_one_le_right (ho.nonneg R hi)
        (log_gain (ho.nonzero R hi) (ho.simple R hi) (he R hi) hz hd))
    intro p h
    have hl := regularValue_le p (ho.nonzero p h) (ho.simple p h) x y hy
    rw [regularValue, if_neg (he p h)] at hl
    exact mul_nonneg (ho.nonneg p h) (sub_nonneg.mpr hl)
  simp_rw [mul_sub,Finset.sum_sub_distrib] at hgain
  unfold dual
  linarith

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] [NullSingletonClass μ]

/-- NullSingletonClass ensures log of zero cannot be silently evaluated as zero
on a set of positive measure. Finite energy supplies this condition in the paper. -/
structure Arithmetic (μ : Measure ℝ) : Prop where
  nonnegative : ∀ᵐ x ∂μ, 0 ≤ x
  first : Integrable (fun x : ℝ => x) μ
  finite : ∀ p : P, p ≠ 0 →
    Integrable (fun x : ℝ => log ‖Polynomial.aeval (x:ℂ) p‖) μ
  lower : ∀ p : P, p ≠ 0 → 0 ≤ ∫ x : ℝ, log ‖Polynomial.aeval (x:ℂ) p‖ ∂μ

omit [IsProbabilityMeasure μ] in
lemma ae_regular (ho : Ordinary A a b) : ∀ᵐ x : ℝ ∂μ, regular A x := by
  apply (eventually_all_finset A).mpr
  intro p hp
  have hn : μ (Complex.ofReal ⁻¹' (↑(rootsOf p) : Set ℂ)) = 0 :=
    ((rootsOf p).finite_toSet.preimage Complex.ofReal_injective.injOn).measure_zero μ
  apply ae_iff.mpr
  refine measure_mono_null ?_ hn
  intro x hx
  by_contra he
  exact hx (TraceRoots.log_eval (ho.nonzero p hp) (ho.simple p hp) _ he).1

omit [NullSingletonClass μ] in
lemma integrated_slack (hm : Arithmetic μ) (ho : Ordinary A a b) :
    Integrable (fun x : ℝ => x - dual A a b x) μ ∧
      (∫ x : ℝ, x - dual A a b x ∂μ) ≤ (∫ x : ℝ, x ∂μ) - b := by
  let f (p : P) (x : ℝ) := a p * log ‖Polynomial.aeval (x:ℂ) p‖
  have hf (p : P) (hp : p ∈ A) : Integrable (f p) μ :=
    (hm.finite p (ho.nonzero p hp)).const_mul (a p)
  have hs := integrable_finsetSum A hf
  have hu : Integrable (fun x => b + ∑ p ∈ A, f p x) μ := (integrable_const (μ:=μ) b).add hs
  refine ⟨hm.first.sub hu,?_⟩
  change (∫ x : ℝ, x - (b + ∑ p ∈ A, f p x) ∂μ) ≤ _
  rw [integral_sub hm.first hu,integral_add (integrable_const b) hs,integral_const,
    integral_finsetSum A hf]
  simp only [probReal_univ,one_smul]
  apply sub_le_sub_left
  apply le_add_of_nonneg_right
  apply Finset.sum_nonneg
  intro p hp
  unfold f
  rw [integral_const_mul]
  exact mul_nonneg (ho.nonneg p hp) (hm.lower p (ho.nonzero p hp))

def nearRoot (L H : ℝ) (R : P) (z : ℂ) := {x : ℝ | ‖(x:ℂ)-z‖ < radius L H R}

lemma open_near : IsOpen (nearRoot L H R z) :=
  isOpen_lt (Complex.continuous_ofReal.sub continuous_const).norm continuous_const

theorem near_root_mass (hm : Arithmetic μ) (h : Approximates L)
    (hH : L < H) (hc : 4*C ≤ H) (hr : Target R)
    (ht : mean R < L) (hz : z ∈ R.aroots ℂ) :
    μ.real (nearRoot L H R z) * (coeff L H R/2) ≤ (∫ x : ℝ, x ∂μ) - L := by
  let U := nearRoot L H R z
  let d := coeff L H R/2
  have hu : MeasurableSet U := open_near.measurableSet
  by_contra! hw
  have hlim : (∫ x : ℝ, x ∂μ) - μ.real U * d < L := sub_lt_comm.mp hw
  have hj := max_lt hlim (show (3*L+mean R)/4 < L by linarith)
  obtain ⟨t,h₁,h₂⟩ := exists_between hj
  obtain ⟨A,a,b,hb,ho,hs⟩ := h t h₂
  have h₃ := (max_lt_iff.mp h₁).2
  obtain ⟨hi,hγ⟩ := forced_coefficient hH hc hr ht ho hs (h₃.le.trans hb)
  obtain ⟨hf,hf'⟩ := integrated_slack hm ho
  have hm' : U.indicator (fun _ : ℝ => d) ≤ᵐ[μ] (fun x : ℝ => x - dual A a b x) := by
    filter_upwards [ae_regular ho,hm.nonnegative] with x hx hx'
    by_cases hu' : x ∈ U
    · rw [Set.indicator_of_mem hu']
      exact slack_local ho hi hγ (coeff_pos hH hr ht) hz hx' hx hu'
    rw [Set.indicator_of_notMem hu']
    exact sub_nonneg.mpr (closed_linear ho x hx' hx)
  have hu' := (integral_mono_ae ((integrable_const d).indicator hu) hf hm').trans hf'
  rw [integral_indicator hu,setIntegral_const,smul_eq_mul] at hu'
  linarith [(max_lt_iff.mp h₁).1]

/-- Every point of the topological support of a minimizer is separated
quantitatively from every root of a target with mean strictly below L. -/
theorem support_gap (hm : Arithmetic μ) (he : (∫ x : ℝ, x ∂μ) = L)
    (h : Approximates L) (hH : L < H) (hc : 4*C ≤ H) (hr : Target R)
    (ht : mean R < L) (hz : z ∈ R.aroots ℂ) {x : ℝ} (hx : x ∈ μ.support) :
    ((L-mean R)/log (H/(L-mean R)))^2/(256*(C+1)^2) ≤ ‖(x:ℂ)-z‖ := by
  rw [← radius_eq]
  by_contra! hd
  have hm' := Measure.mem_support_iff_forall x |>.mp hx _ (open_near.mem_nhds
    (show x ∈ nearRoot L H R z from hd))
  have hp : 0 < μ.real (nearRoot L H R z) :=
    lt_of_le_of_ne measureReal_nonneg (((measureReal_ne_zero_iff (measure_ne_top μ _)).mpr hm'.ne').symm)
  have hb := near_root_mass hm h hH hc hr ht hz
  rw [he,sub_self] at hb
  exact (mul_pos hp (half_pos (coeff_pos hH hr ht))).not_ge hb

#print axioms support_gap
#print axioms near_root_mass
#print axioms forced_coefficient
end TraceSupport
end

