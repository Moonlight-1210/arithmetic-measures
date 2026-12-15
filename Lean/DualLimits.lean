import LogStrict
import Mathlib.MeasureTheory.Measure.FiniteMeasure

/-!
Control of weak limits by logarithmic energy on the entire complex plane.
The limits may have atoms, and neither limiting self energy is required
to exist. The convergence hypothesis tests only bounded monomials of the
six normalized coordinates, including the constant function.
-/
noncomputable section
open MeasureTheory Real Filter Finset
open scoped Topology Classical
namespace LogKernel

def gap (μ ν : Measure ℂ) := -(energy μ μ + energy ν ν - 2 * energy μ ν)

structure RegularPair (μ ν : Measure ℂ) : Prop where
  left : Integrable (fun x => log (d x)) μ
  right : Integrable (fun x => log (d x)) ν
  aa : good μ μ
  bb : good ν ν
  ab : good μ ν
  mass : μ.real Set.univ = ν.real Set.univ

variable {μ ν : Measure ℂ}

theorem word_estimate [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    [NullSingletonClass μ] [NullSingletonClass ν] (h : RegularPair μ ν)
    {n : ℕ} (w : Fin (n+1) → Fin 6) :
    ((∫ x, mon w x ∂μ) - (∫ x, mon w x ∂ν))^2 ≤ 2*(n+1:ℝ)*gap μ ν := by
  have ht := energy_expansion μ ν h.left h.right h.aa h.bb h.ab h.mass
  have hl : discrepancy μ ν (n+1)/(n+1:ℝ) ≤
      -2 * (energy μ μ + energy ν ν - 2*energy μ ν) := by
    apply ge_of_tendsto ht
    filter_upwards [eventually_gt_atTop n] with i hi
    exact single_le_sum (f:=fun j => discrepancy μ ν (j+1)/(j+1:ℝ))
      (fun j _ => div_nonneg (discrepancy_nn μ ν _) (by positivity)) (mem_range.mpr hi)
  have hw : ((∫ x, mon w x ∂μ) - (∫ x, mon w x ∂ν))^2 ≤ discrepancy μ ν (n+1) :=
    single_le_sum (f:=fun i : Fin (n+1) → Fin 6 =>
      ((∫ x, mon i x ∂μ) - (∫ x, mon i x ∂ν))^2) (fun i _ => sq_nonneg _) (mem_univ w)
  refine hw.trans (((div_le_iff₀ (by positivity)).mp hl).trans ?_)
  unfold gap
  exact le_of_eq (by ring)

def Tests (a : ℕ → Measure ℂ) (α : Measure ℂ) : Prop :=
  ∀ (n : ℕ) (w : Fin n → Fin 6),
    Tendsto (fun k => ∫ x, mon w x ∂a k) atTop (𝓝 (∫ x, mon w x ∂α))

lemma vc (i : Fin 6) : Continuous (v i) := by
  unfold v
  have hd : Continuous d := by unfold d; fun_prop
  have hn : ∀ x, d x ≠ 0 := fun x => (dp x).ne'
  fin_cases i <;> simp
  · exact hd.inv₀ hn
  · exact (continuous_id.norm.pow 2).div hd hn
  · exact Complex.continuous_re.div hd hn
  · exact Complex.continuous_re.div hd hn
  · exact Complex.continuous_im.div hd hn
  · exact Complex.continuous_im.div hd hn

theorem tests_of_weak {a : ℕ → FiniteMeasure ℂ} {α : FiniteMeasure ℂ}
    (h : Tendsto a atTop (𝓝 α)) : Tests (fun j => (a j : Measure ℂ)) α := by
  intro n w
  have hm : Continuous (mon w) :=
    continuous_finsetProd _ (fun j _ => vc (w j))
  have hb (x : ℂ) : ‖mon w x‖ ≤ 1 := by
    rw [Real.norm_eq_abs,mon,Finset.abs_prod]
    exact prod_le_one (fun _ _ => abs_nonneg _) (fun i _ => v_bound _ _)
  have hdist (x y : ℂ) : dist (mon w x) (mon w y) ≤ 2 := by
    rw [dist_eq_norm]
    exact (norm_sub_le _ _).trans (by linarith [hb x,hb y])
  exact FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp h
    (BoundedContinuousFunction.mkOfBound ⟨mon w,hm⟩ 2 hdist)

theorem same_limit (a b : ℕ → Measure ℂ)
    [∀ k, IsFiniteMeasure (a k)] [∀ k, IsFiniteMeasure (b k)]
    [∀ k, NullSingletonClass (a k)] [∀ k, NullSingletonClass (b k)]
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hr : ∀ k, RegularPair (a k) (b k))
    (ha : Tests a μ) (hb : Tests b ν)
    {e : ℕ → ℝ} (he : Tendsto e atTop (𝓝 0))
    (hu : ∀ k, gap (a k) (b k) ≤ e k) :
    μ = ν := by
  apply (emb_meas.measurableEmbedding emb_inj).map_injective
  apply cube_ext
  intro n w
  simp only [ContinuousMap.one_apply,one_mul]
  rw [integral_map emb_meas.aemeasurable (word w).continuous.aestronglyMeasurable,
    integral_map emb_meas.aemeasurable (word w).continuous.aestronglyMeasurable]
  change (∫ x, mon w x ∂μ) = ∫ x, mon w x ∂ν
  cases n with
  | zero =>
    refine tendsto_nhds_unique_of_eventuallyEq (ha 0 w) (hb 0 w) ?_
    exact Eventually.of_forall (fun j => by simpa [mon] using (hr j).mass)
  | succ j =>
    have hlim := ((ha _ w).sub (hb _ w)).pow 2
    have ht := he.const_mul (2*((j:ℝ)+1))
    rw [mul_zero] at ht
    have hz := le_of_tendsto_of_tendsto hlim ht (Eventually.of_forall fun k =>
      (word_estimate (hr k) w).trans (mul_le_mul_of_nonneg_left (hu k) (by positivity)))
    nlinarith

/-- The mass-normalized scalar step in the limit of the small-weight
part of any selected sublist. The symbols A,B denote the scaled target
and circle measure. U incorporates the dual error and the diagonal cost. -/
lemma diffuse_bound {A B : Measure ℂ} [IsFiniteMeasure A] [IsFiniteMeasure B]
    [NullSingletonClass A] [NullSingletonClass B] (h : RegularPair A B)
    {M E U : ℝ} (hE : 0 ≤ E) (hb : gap A B + M^2 * E ≤ U) :
    gap A B ≤ U ∧ M^2 * E ≤ U := by
  have hn := conditional_negative A B h.left h.right h.aa h.bb h.ab h.mass
  unfold gap at *
  constructor <;> nlinarith [mul_nonneg (sq_nonneg M) hE]

theorem diffuse_limit (a b : ℕ → Measure ℂ)
    [∀ k, IsFiniteMeasure (a k)] [∀ k, IsFiniteMeasure (b k)]
    [∀ k, NullSingletonClass (a k)] [∀ k, NullSingletonClass (b k)]
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hr : ∀ k, RegularPair (a k) (b k))
    (ha : Tests a μ) (hb : Tests b ν)
    {U M : ℕ → ℝ} {m E : ℝ} (hE : 0 ≤ E)
    (he : Tendsto U atTop (𝓝 0)) (hm : Tendsto M atTop (𝓝 m))
    (hu : ∀ k, gap (a k) (b k) + M k ^ 2 * E ≤ U k) :
    μ = ν ∧ m*E = 0 := by
  have hs (k : ℕ) := diffuse_bound (hr k) hE (hu k)
  refine ⟨same_limit a b hr ha hb he (fun k => (hs k).1),?_⟩
  have hv := le_of_tendsto_of_tendsto ((hm.pow 2).mul_const E) he
    (Eventually.of_forall fun k => (hs k).2)
  rcases hE.eq_or_lt with he'|hp
  · rw [← he',mul_zero]
  by_cases hm' : m = 0
  · rw [hm',zero_mul]
  exact False.elim ((mul_pos (sq_pos_of_ne_zero hm') hp).not_ge hv)

#print axioms word_estimate
#print axioms tests_of_weak
#print axioms same_limit
#print axioms diffuse_limit
end LogKernel
