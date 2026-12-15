import RootSplit
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.MeasureTheory.Measure.Sub

/-! Weak convergence of the literal remainder on the original subsequence.
All blocks are finite measures, covering sums of point masses at roots. -/

noncomputable section
open MeasureTheory Filter Finset
open scoped Topology Classical ENNReal BoundedContinuousFunction

namespace RootSplit
variable {ι : Type*}

def degree (Z : ι → FiniteMeasure ℂ) (i : ι) :=
  (Z i : Measure ℂ).real Set.univ

def roots (Z : ι → FiniteMeasure ℂ) (c : ι → ℝ) : Measure ℂ :=
  Measure.sum fun i => ENNReal.ofReal (c i) • (Z i : Measure ℂ)

variable {Z : ι → FiniteMeasure ℂ} {c : ι → ℝ}

lemma roots_apply (hc : ∀ i, 0 ≤ c i) (hs : Summable fun i => c i * degree Z i)
    {s : Set ℂ} (hm : MeasurableSet s) :
    roots Z c s = ENNReal.ofReal (∑' i, c i * (Z i : Measure ℂ).real s) := by
  have hnon : ∀ i, 0 ≤ c i * (Z i : Measure ℂ).real s :=
    fun i => mul_nonneg (hc i) measureReal_nonneg
  have hsum := hs.of_nonneg_of_le hnon (fun i =>
    mul_le_mul_of_nonneg_left (measureReal_mono (Set.subset_univ s)) (hc i))
  rw [roots, Measure.sum_apply _ hm, ENNReal.ofReal_tsum_of_nonneg hnon hsum]
  refine tsum_congr ?_
  intro i
  rw [Measure.smul_apply,smul_eq_mul, ENNReal.ofReal_mul (hc i),measureReal_def,
    ENNReal.ofReal_toReal (measure_ne_top _ _)]

lemma roots_finite (hc : ∀ i, 0 ≤ c i) (hs : Summable fun i => c i * degree Z i) :
    IsFiniteMeasure (roots Z c) := by
  refine ⟨?_⟩
  rw [roots_apply hc hs MeasurableSet.univ]
  exact ENNReal.ofReal_lt_top

def bundle (Z : ι → FiniteMeasure ℂ) (c : ι → ℝ)
    (hc : ∀ i, 0 ≤ c i) (hs : Summable fun i => c i * degree Z i) : FiniteMeasure ℂ :=
  ⟨roots Z c, roots_finite hc hs⟩

lemma roots_integral (hc : ∀ i, 0 ≤ c i) (hs : Summable fun i => c i * degree Z i)
    (f : ℂ →ᵇ ℝ) :
    (∫ x, f x ∂roots Z c) = ∑' i, c i * ∫ x, f x ∂(Z i : Measure ℂ) := by
  have := roots_finite hc hs
  have hi := f.integrable (roots Z c)
  unfold roots at hi ⊢
  rw [integral_sum_measure hi]
  refine tsum_congr ?_
  intro i
  rw [integral_smul_measure, ENNReal.toReal_ofReal (hc i),smul_eq_mul]

variable {a : ℕ → ι → ℝ} {β H : ι → ℝ} {C : ℝ}
namespace Budget
variable (B : Budget a β (degree Z) H C)
include B

theorem keep_summable (n : ℕ) :
    Summable (fun i => keep a β n i * degree Z i) :=
  (B.row_summable n).of_nonneg_of_le
    (fun i => mul_nonneg (B.keep_nonneg n i) (B.d_nonneg i))
    (fun i => mul_le_mul_of_nonneg_right
      (by linarith [(partition a β n i).1, B.rest_nonneg n i]) (B.d_nonneg i))

theorem rest_summable (n : ℕ) :
    Summable (fun i => rest a β n i * degree Z i) :=
  (B.row_summable n).of_nonneg_of_le
    (fun i => mul_nonneg (B.rest_nonneg n i) (B.d_nonneg i))
    (fun i => mul_le_mul_of_nonneg_right
      (by linarith [(partition a β n i).1, B.keep_nonneg n i]) (B.d_nonneg i))

def whole (n : ℕ) : FiniteMeasure ℂ :=
  bundle Z (a n) (B.nonneg n) (B.row_summable n)

def atoms (n : ℕ) : FiniteMeasure ℂ :=
  bundle Z (keep a β n) (B.keep_nonneg n) (B.keep_summable n)

def remainder (n : ℕ) : FiniteMeasure ℂ :=
  bundle Z (rest a β n) (B.rest_nonneg n) (B.rest_summable n)

def limitAtoms : FiniteMeasure ℂ :=
  bundle Z β B.beta_nonneg B.limits_summable

theorem exact_split (n : ℕ) :
    (B.atoms n : Measure ℂ) + (B.remainder n : Measure ℂ) = (B.whole n : Measure ℂ) := by
  change roots Z (keep a β n) + roots Z (rest a β n) = roots Z (a n)
  unfold roots
  rw [Measure.sum_add_sum]
  congr 1
  funext i
  rw [← add_smul,← ENNReal.ofReal_add (B.keep_nonneg n i) (B.rest_nonneg n i),
    (partition a β n i).1]

theorem weighted_test {g : ι → ℝ} {L : ℝ}
    (hg : ∀ i, |g i| ≤ L * degree Z i) :
    Tendsto (fun n => ∑' i, keep a β n i * g i) atTop (𝓝 (∑' i, β i * g i)) := by
  apply tendsto_tsum_of_dominated_convergence (B.limits_summable.mul_left (2*L))
  · intro i
    exact (B.keep_limit i).mul_const (g i)
  · apply Eventually.of_forall
    intro n i
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (B.keep_nonneg n i)]
    have hk : keep a β n i ≤ 2 * β i := by
      unfold keep
      split
      · assumption
      · linarith [B.beta_nonneg i]
    calc
      _ ≤ 2 * β i * (L * degree Z i) :=
        mul_le_mul hk (hg i) (abs_nonneg _) (by linarith [B.beta_nonneg i])
      _ = _ := by ring

theorem atoms_setwise {s : Set ℂ} (hs : MeasurableSet s) :
    Tendsto (fun n => (B.atoms n : Measure ℂ) s) atTop (𝓝 ((B.limitAtoms : Measure ℂ) s)) := by
  change Tendsto (fun n => roots Z (keep a β n) s) _ (𝓝 (roots Z β s))
  simp_rw [fun n => roots_apply (B.keep_nonneg n) (B.keep_summable n) hs,
    roots_apply B.beta_nonneg B.limits_summable hs]
  apply ENNReal.tendsto_ofReal
  apply B.weighted_test (L:=1)
  intro i
  rw [one_mul,abs_of_nonneg measureReal_nonneg]
  exact measureReal_mono (Set.subset_univ _)

theorem atoms_weak : Tendsto B.atoms atTop (𝓝 B.limitAtoms) := by
  refine FiniteMeasure.tendsto_iff_forall_integral_tendsto.mpr ?_
  intro f
  change Tendsto (fun n => ∫ x, f x ∂roots Z (keep a β n)) _ (𝓝 (∫ x, f x ∂roots Z β))
  simp_rw [fun n => roots_integral (B.keep_nonneg n) (B.keep_summable n) f,
    roots_integral B.beta_nonneg B.limits_summable f]
  apply B.weighted_test (L:=‖f‖)
  intro i
  rw [← Real.norm_eq_abs]
  exact norm_integral_le_of_norm_le_const (Eventually.of_forall f.norm_coe_le_norm)

theorem atoms_le {ρ : FiniteMeasure ℂ} (hρ : Tendsto B.whole atTop (𝓝 ρ)) :
    (B.limitAtoms : Measure ℂ) ≤ (ρ : Measure ℂ) := by
  apply Measure.le_iff.mpr
  intro s hs
  rw [hs.measure_eq_iSup_isClosed_of_ne_top (measure_ne_top _ s)]
  refine iSup_le fun F => iSup_le fun hF => iSup_le fun hc => ?_
  apply le_trans _ (measure_mono hF)
  have hle : ∀ᶠ n in atTop, (B.atoms n : Measure ℂ) F ≤ (B.whole n : Measure ℂ) F := by
    apply Eventually.of_forall
    intro n
    rw [← B.exact_split,Measure.add_apply]
    exact le_add_of_nonneg_right bot_le
  rw [← (B.atoms_setwise hc.measurableSet).limsup_eq]
  exact (limsup_le_limsup hle).trans
    (FiniteMeasure.limsup_measure_closed_le_of_tendsto hρ hc)

def diffuse (ρ : FiniteMeasure ℂ) : FiniteMeasure ℂ :=
  ⟨(ρ : Measure ℂ) - (B.limitAtoms : Measure ℂ), inferInstance⟩

theorem limit_split {ρ : FiniteMeasure ℂ} (hρ : Tendsto B.whole atTop (𝓝 ρ)) :
    (B.limitAtoms : Measure ℂ) + (B.diffuse ρ : Measure ℂ) = (ρ : Measure ℂ) := by
  rw [add_comm]
  exact Measure.sub_add_cancel_of_le (B.atoms_le hρ)

theorem remainder_weak {ρ : FiniteMeasure ℂ} (hρ : Tendsto B.whole atTop (𝓝 ρ)) :
    Tendsto B.remainder atTop (𝓝 (B.diffuse ρ)) := by
  refine FiniteMeasure.tendsto_iff_forall_integral_tendsto.mpr ?_
  intro f
  have h := (FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp hρ f).sub
    (FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp B.atoms_weak f)
  have hrow (n : ℕ) :
      (∫ x, f x ∂(B.whole n : Measure ℂ)) - (∫ x, f x ∂(B.atoms n : Measure ℂ)) =
        ∫ x, f x ∂(B.remainder n : Measure ℂ) := by
    rw [← B.exact_split,integral_add_measure (f.integrable _) (f.integrable _)]
    abel
  have hlim : (∫ x, f x ∂(ρ : Measure ℂ)) - (∫ x, f x ∂(B.limitAtoms : Measure ℂ)) =
        ∫ x, f x ∂(B.diffuse ρ : Measure ℂ) := by
    rw [← B.limit_split hρ,integral_add_measure (f.integrable _) (f.integrable _)]
    abel
  simpa only [hrow,hlim] using h

end Budget

#print axioms Budget.atoms_setwise
#print axioms Budget.atoms_weak
#print axioms Budget.limit_split
#print axioms Budget.remainder_weak
end RootSplit

