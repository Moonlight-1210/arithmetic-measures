import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases

/-!
Plane logarithmic energy. A six-coordinate Gram lift gives a positive
series for the negative normalized kernel. The measures in this file are
finite positive measures. Cross and self integrability are explicit.
-/
noncomputable section
open MeasureTheory Real Filter Finset
open scoped Topology Classical

namespace LogKernel
def d (x : ℂ) := 1 + ‖x‖^2
lemma dp (x : ℂ) : 0 < d x := by unfold d; positivity

def K (x y : ℂ) := 1 - ‖x-y‖^2 / (d x * d y)

def v (i : Fin 6) (x : ℂ) : ℝ :=
  if i = 0 then 1/d x else if i = 1 then ‖x‖^2/d x else
    if i = 2 ∨ i = 3 then x.re / d x else x.im / d x

lemma gram (x y : ℂ) : K x y = ∑ i, v i x * v i y := by
  simp [Fin.sum_univ_succ, v, K]
  have hx := dp x
  have hy := dp y
  field_simp
  simp only [d,Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im]
  ring

lemma K_nn (x y : ℂ) : 0 ≤ K x y := by
  have h : 0 < d x * d y := mul_pos (dp _) (dp _)
  rw [K, sub_nonneg, div_le_iff₀ h,one_mul]
  have he : d x * d y - ‖x-y‖^2 =
      (1+x.re*y.re+x.im*y.im)^2 + (x.re*y.im-x.im*y.re)^2 := by
    simp only [d,Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im]
    ring
  exact sub_nonneg.mp (he.symm ▸ (by positivity : 0 ≤
    (1+x.re*y.re+x.im*y.im)^2 + (x.re*y.im-x.im*y.re)^2))

lemma K_lt {x y : ℂ} (h : x ≠ y) : K x y < 1 := by
  exact sub_lt_self _ (div_pos (pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr h)) _)
    (mul_pos (dp _) (dp _)))

lemma v_bound (i : Fin 6) (x : ℂ) : |v i x| ≤ 1 := by
  have hn : v i x * v i x ≤ ∑ j, v j x * v j x :=
    single_le_sum (f := fun j => v j x * v j x) (fun j _ => mul_self_nonneg _) (mem_univ i)
  rw [← gram, K, sub_self,norm_zero,zero_pow (by decide : 2 ≠ 0),
    zero_div,sub_zero] at hn
  nlinarith [sq_abs (v i x)]

lemma vm (i : Fin 6) : Measurable (v i) := by
  unfold v d
  fin_cases i <;> simp <;> fun_prop

def mon {n : ℕ} (w : Fin n → Fin 6) (x : ℂ) := ∏ i, v (w i) x

lemma mon_int (μ : Measure ℂ) [IsFiniteMeasure μ] {n : ℕ} (w : Fin n → Fin 6) :
    Integrable (mon w) μ := by
  apply (integrable_const (1:ℝ)).mono'
  · exact (Finset.measurable_prod _ (fun i _ => vm (w i))).aestronglyMeasurable
  · apply Eventually.of_forall
    intro x
    rw [Real.norm_eq_abs,mon,Finset.abs_prod]
    exact prod_le_one (fun _ _ => abs_nonneg _) (fun i _ => v_bound _ _)

lemma kpow (x y : ℂ) (n : ℕ) :
    K x y ^ n = ∑ w : Fin n → Fin 6, mon w x * mon w y := by
  have he := Finset.prod_univ_sum (fun _ : Fin n => (univ : Finset (Fin 6)))
    (fun _ i => v i x * v i y)
  simpa only [← gram,prod_const, card_univ,Fintype.card_fin,prod_mul_distrib,
    Fintype.piFinset_univ,mon] using he

variable (μ ν : Measure ℂ) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
def moment (n : ℕ) := ∫ p : ℂ × ℂ, K p.1 p.2 ^ n ∂μ.prod ν

lemma pow_int (n : ℕ) : Integrable (fun p : ℂ × ℂ => K p.1 p.2 ^ n) (μ.prod ν) := by
  simp_rw [kpow]
  exact integrable_finsetSum _ fun w _ => (mon_int μ w).mul_prod (mon_int ν w)

lemma moment_eq (n : ℕ) :
    moment μ ν n = ∑ w : Fin n → Fin 6, (∫ x, mon w x ∂μ) * (∫ x, mon w x ∂ν) := by
  unfold moment
  simp_rw [kpow]
  rw [integral_finsetSum _ (fun w _ => (mon_int μ w).mul_prod (mon_int ν w))]
  simp_rw [integral_prod_mul]

theorem diff_moment (n : ℕ) : moment μ μ n + moment ν ν n - 2*moment μ ν n =
    ∑ w : Fin n → Fin 6, ((∫ x, mon w x ∂μ) - (∫ x, mon w x ∂ν))^2 := by
  rw [moment_eq, moment_eq,moment_eq,Finset.mul_sum,← sum_add_distrib,← sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

def energy := ∫ p : ℂ × ℂ, log ‖p.1-p.2‖ ∂μ.prod ν
def potential := ∫ x : ℂ, log (d x) ∂μ
def good := Integrable (fun p : ℂ × ℂ => log ‖p.1-p.2‖) (μ.prod ν)
def tail (n : ℕ) (p : ℂ × ℂ) := ∑ j ∈ range n, K p.1 p.2 ^ (j+1) / (j+1:ℝ)
def lift (p : ℂ × ℂ) := log (d p.1) + log (d p.2) - 2 * log ‖p.1-p.2‖

lemma tail_limit {p : ℂ × ℂ} (h : p.1 ≠ p.2) :
    Tendsto (fun n => tail n p) atTop (𝓝 (lift p)) := by
  have hh := Real.hasSum_pow_div_log_of_abs_lt_one
    ((abs_of_nonneg (K_nn p.1 p.2)).trans_lt (K_lt h))
  have he : -log (1 - K p.1 p.2) = lift p := by
    have hp := norm_pos_iff.mpr (sub_ne_zero.mpr h)
    rw [K, sub_sub_cancel,log_div (by positivity) (mul_pos (dp _) (dp _)).ne',
      log_mul (dp _).ne' (dp _).ne', log_pow]
    unfold lift
    norm_num
  rw [← he]
  exact hh.tendsto_sum_nat

lemma tail_dom {p : ℂ × ℂ} (h : p.1 ≠ p.2) (n : ℕ) : ‖tail n p‖ ≤ lift p := by
  have hp (i : ℕ) : 0 ≤ K p.1 p.2 ^ (i+1) / (i+1:ℝ) :=
    div_nonneg (pow_nonneg (K_nn _ _) _) (by positivity)
  rw [Real.norm_of_nonneg (show 0 ≤ tail n p from sum_nonneg (fun i _ => hp i))]
  have hmon : Monotone (fun j => tail j p) := by
    intro i j h'
    exact sum_le_sum_of_subset_of_nonneg (range_mono h') (fun t _ _ => hp t)
  exact hmon.ge_of_tendsto (tail_limit h) n

omit [IsFiniteMeasure μ] in
lemma diagonal [NullSingletonClass ν] :
    ∀ᵐ p : ℂ × ℂ ∂μ.prod ν, p.1 ≠ p.2 := by
  apply ae_iff.mpr
  simp only [ne_eq,not_not]
  rw [Measure.prod_apply (measurableSet_eq_fun measurable_fst measurable_snd)]
  have h (x : ℂ) : Prod.mk x ⁻¹' {p : ℂ × ℂ | p.1 = p.2} = {x} := by
    ext y
    simp [eq_comm]
  simp_rw [h, measure_singleton]
  simp

def part (n : ℕ) := ∑ j ∈ range n, moment μ ν (j+1) / (j+1:ℝ)
def cost := ν.real Set.univ * potential μ + μ.real Set.univ * potential ν - 2*energy μ ν

lemma cost_limit [NullSingletonClass ν]
    (hm : Integrable (fun x => log (d x)) μ)
    (hn : Integrable (fun x => log (d x)) ν) (h : good μ ν) :
    Tendsto (part μ ν) atTop (𝓝 (cost μ ν)) := by
  unfold good at h
  have hi : Integrable lift (μ.prod ν) :=
    ((hm.comp_fst ν).add (hn.comp_snd μ)).sub (h.const_mul 2)
  have hs (j : ℕ) := (pow_int μ ν (j+1)).div_const (j+1:ℝ)
  have ht := tendsto_integral_of_dominated_convergence (μ:=μ.prod ν)
    (F:=tail) (f:=lift) lift
    (fun n => (integrable_finsetSum (range n) (fun j _ => hs j)).aestronglyMeasurable)
    hi (fun n => (diagonal μ ν).mono fun _ hp => tail_dom hp n)
    ((diagonal μ ν).mono fun _ hp => tail_limit hp)
  have he (n : ℕ) : (∫ p, tail n p ∂μ.prod ν) = part μ ν n := by
    unfold tail part moment
    rw [integral_finsetSum _ (fun j _ => hs j)]
    simp_rw [integral_div]
  simp_rw [he] at ht
  unfold lift at ht
  have hsum : Integrable (fun p : ℂ × ℂ => log (d p.1) + log (d p.2)) (μ.prod ν) :=
    (hm.comp_fst ν).add (hn.comp_snd μ)
  rw [integral_sub hsum (h.const_mul 2),
    integral_add (hm.comp_fst ν) (hn.comp_snd μ), integral_fun_fst (fun x => log (d x)),
    integral_fun_snd (fun x => log (d x)),
    integral_const_mul,smul_eq_mul,smul_eq_mul] at ht
  exact ht

def discrepancy (n : ℕ) := ∑ w : Fin n → Fin 6,
  ((∫ x, mon w x ∂μ) - (∫ x, mon w x ∂ν))^2

omit [IsFiniteMeasure μ] [IsFiniteMeasure ν] in
lemma discrepancy_nn (n : ℕ) : 0 ≤ discrepancy μ ν n :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

variable [NullSingletonClass μ] [NullSingletonClass ν]
variable (hm : Integrable (fun x => log (d x)) μ)
  (hn : Integrable (fun x => log (d x)) ν)
  (hmm : good μ μ) (hnn : good ν ν) (hmn : good μ ν)
  (heq : μ.real Set.univ = ν.real Set.univ)

include hm hn hmm hnn hmn heq in
theorem energy_expansion :
    Tendsto (fun n => ∑ j ∈ range n, discrepancy μ ν (j+1)/(j+1:ℝ)) atTop
      (𝓝 (-2 * (energy μ μ + energy ν ν - 2*energy μ ν))) := by
  have ht := ((cost_limit μ μ hm hm hmm).add (cost_limit ν ν hn hn hnn)).sub
    ((cost_limit μ ν hm hn hmn).const_mul 2)
  have hcost : cost μ μ + cost ν ν - 2*cost μ ν =
      -2 * (energy μ μ + energy ν ν - 2*energy μ ν) := by
    unfold cost
    rw [heq]
    ring
  rw [hcost] at ht
  refine ht.congr' (Eventually.of_forall ?_)
  intro n
  simp only [part,mul_sum,← sum_add_distrib,← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  rw [← mul_div_assoc,← add_div, ← sub_div,diff_moment]
  rfl

include hm hn hmm hnn hmn heq in
theorem conditional_negative :
    energy μ μ + energy ν ν - 2*energy μ ν ≤ 0 := by
  have ht := energy_expansion μ ν hm hn hmm hnn hmn heq
  have h := ge_of_tendsto ht (Eventually.of_forall fun n =>
    sum_nonneg (fun j _ => div_nonneg (discrepancy_nn μ ν _) (by positivity)))
  linarith

include hm hn hmm hnn hmn heq in
theorem equality_moments (hz : energy μ μ + energy ν ν - 2*energy μ ν = 0)
    {n : ℕ} (w : Fin (n+1) → Fin 6) :
    (∫ x, mon w x ∂μ) = ∫ x, mon w x ∂ν := by
  have ht := energy_expansion μ ν hm hn hmm hnn hmn heq
  have hl : discrepancy μ ν (n+1)/(n+1:ℝ) ≤
      -2 * (energy μ μ + energy ν ν - 2*energy μ ν) := by
    apply ge_of_tendsto ht
    filter_upwards [eventually_gt_atTop n] with i hi
    exact single_le_sum (f:=fun j => discrepancy μ ν (j+1)/(j+1:ℝ))
      (fun j _ => div_nonneg (discrepancy_nn μ ν _) (by positivity)) (mem_range.mpr hi)
  rw [hz,mul_zero,div_le_iff₀ (by positivity),zero_mul] at hl
  have h0 := le_antisymm hl (discrepancy_nn μ ν _)
  have hw := (sum_eq_zero_iff_of_nonneg (s:=univ) (f:=fun i : Fin (n+1) → Fin 6 =>
    ((∫ x, mon i x ∂μ) - (∫ x, mon i x ∂ν))^2) (fun i _ => sq_nonneg _)).mp h0 w (mem_univ w)
  nlinarith
#print axioms energy_expansion
#print axioms conditional_negative
#print axioms equality_moments
end LogKernel
