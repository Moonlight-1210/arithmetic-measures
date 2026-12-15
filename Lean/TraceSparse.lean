import TraceSparseFinite

noncomputable section
open MeasureTheory Filter Polynomial TraceRoots TraceExceptions TraceNormalize TraceEmpirical
open Real SmithEnergy TraceLimit
open scoped Classical ENNReal Topology
namespace TraceRepulsion
namespace Sparse

lemma roof_cont (N : ℕ) : Continuous (roof N) := by
  have := cont_a
  unfold roof
  fun_prop

lemma roof_bound (N : ℕ) (x : ℝ) : |roof N x| ≤ 2 * a x := by
  unfold roof
  rw [abs_of_nonneg (by linarith [min_le_right (N:ℝ) (a x),a_nonneg x] :
    0 ≤ 2*a x - min (N:ℝ) (a x))]
  exact sub_le_self _ (le_min (by positivity) (a_nonneg x))

lemma roof_growth (N : ℕ) : ∃ C : ℝ, ∀ x : ℝ, 0 ≤ x → |roof N x| ≤ C*(1+x) := by
  obtain ⟨C,h⟩ := linear_a
  refine ⟨2*C,fun x hx => (roof_bound _ _).trans ?_⟩
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans (h x hx)) (by norm_num)

lemma roof_limit {μ : Measure ℝ} (ha : Integrable a μ) :
    Tendsto (fun n => ∫ x, roof n x ∂μ) atTop (𝓝 (∫ x, a x ∂μ)) := by
  apply tendsto_integral_of_dominated_convergence (fun x => 2 * a x)
    (fun n => (roof_cont n).aestronglyMeasurable) (ha.const_mul 2)
  · exact fun n => Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact roof_bound n x
  refine Eventually.of_forall fun x => tendsto_const_nhds.congr' ?_
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (a x))] with n hn
  rw [roof,min_eq_right hn]
  ring

lemma cutoff_error :
    Tendsto (fun N => (∫ x, roof N x ∂(optimal : Measure ℝ)) +
      (∫ x, roof N x ∂(optimal : Measure ℝ)) + constant N * 0 -
      (∫ p, cut N p ∂(optimal : Measure ℝ).prod (optimal : Measure ℝ))) atTop (𝓝 0) := by
  obtain ⟨hn,hl,_⟩ := SmithEnergy.Global.energy_bound property.1
  have he := (identify property.1 property.2).2.1
  have ha := a_int property.1
  have hr := roof_limit ha
  have hh := (hr.add hr).sub (cut_integral_limit ha hl)
  rw [he,mul_zero,sub_zero,← two_mul,sub_self] at hh
  simpa only [mul_zero,add_zero] using hh

variable {R S : ℕ → P}
  (hR : ∀ n, Target (R n)) (hinj : Function.Injective R)
  (ht : Tendsto (fun n => TraceExceptions.mean (R n)) atTop (𝓝 dualValue))
  (hS : ∀ n, Target (S n)) (hinjS : Function.Injective S)
  (htS : Tendsto (fun n => TraceExceptions.mean (S n)) atTop (𝓝 dualValue))

include hR hinj ht hS hinjS htS in
/-- Uniform absolute continuity of pairwise log distances over arbitrary
arrays of weights in [0,1] whose mean tends to zero. -/
theorem weighted_tendsto (v : ℕ → ℂ → ℂ → ℝ)
    (hv : ∀ n, ∀ z ∈ rootsOf (R n), ∀ w ∈ rootsOf (S n), v n z w ∈ Set.Icc 0 1)
    (hw : Tendsto (fun n => block (R n) (S n) (v n)) atTop (𝓝 0)) :
    Tendsto (fun n => weighted (R n) (S n) (v n)) atTop (𝓝 0) := by
  have hr := empirical hR hinj ht
  have hs := empirical hS hinjS htS
  refine tendsto_order.mpr ⟨fun b hb => Eventually.of_forall fun n =>
    hb.trans_le (div_nonneg (Finset.sum_nonneg fun z hz => Finset.sum_nonneg fun w hw =>
      mul_nonneg (hv n z hz w hw).1 (abs_nonneg _)) (by positivity)),fun b hb => ?_⟩
  obtain ⟨N,hN⟩ := (cutoff_error.eventually
    (gt_mem_nhds (show 0 < 2*b by positivity))).exists
  have h₁ := hr.2 (roof N) (roof_cont N) (roof_growth N)
  have h₂ := hs.2 (roof N) (roof_cont N) (roof_growth N)
  have hl := ((h₁.add h₂).add (hw.const_mul (constant N))).sub (weak_cut hr.1 hs.1 N)
  filter_upwards [hl.eventually (gt_mem_nhds hN)] with n hn
  linarith [finite_bound (hR n) (hS n) N (v n) (hv n)]

def mask (A : Finset (ℂ × ℂ)) (z w : ℂ) : ℝ := if (z,w) ∈ A then 1 else 0

lemma restrict_block {R S : P} {A : Finset (ℂ × ℂ)} (ha : A ⊆ rootsOf R ×ˢ rootsOf S)
    (f : ℂ → ℂ → ℝ) :
    block R S (fun z w => mask A z w * f z w) =
      (∑ p ∈ A, f p.1 p.2) / ((R.natDegree:ℝ)*S.natDegree) := by
  have he : (rootsOf R ×ˢ rootsOf S).filter (fun p => p ∈ A) = A := by
    ext p
    exact Finset.mem_filter.trans (and_iff_right_of_imp (fun h => ha h))
  rw [block,← Finset.sum_product']
  simp only [mask,Prod.mk.eta,ite_mul,one_mul,zero_mul,← Finset.sum_filter,he]

include hR hinj ht hS hinjS htS in
/-- Arbitrary exceptional pairs of asymptotic density zero carry
asymptotically no absolute logarithmic interaction. -/
theorem subset_tendsto (A : ℕ → Finset (ℂ × ℂ))
    (ha : ∀ n, A n ⊆ rootsOf (R n) ×ˢ rootsOf (S n))
    (hw : Tendsto (fun n => ((A n).card:ℝ) / (((R n).natDegree:ℝ)*(S n).natDegree))
      atTop (𝓝 0)) :
    Tendsto (fun n => (∑ p ∈ A n, |log ‖p.1-p.2‖|) /
      (((R n).natDegree:ℝ)*(S n).natDegree)) atTop (𝓝 0) := by
  have hb : Tendsto (fun n => block (R n) (S n) (mask (A n))) atTop (𝓝 0) := by
    apply hw.congr'
    exact Eventually.of_forall fun n => by
      simpa using (restrict_block (ha n) (fun _ _ => (1:ℝ))).symm
  have hm (n : ℕ) (z : ℂ) (_ : z ∈ rootsOf (R n)) (w : ℂ) (_ : w ∈ rootsOf (S n)) :
      mask (A n) z w ∈ Set.Icc 0 1 := by unfold mask; split <;> simp
  apply (weighted_tendsto hR hinj ht hS hinjS htS (fun n => mask (A n)) hm hb).congr'
  exact Eventually.of_forall fun n => restrict_block (ha n) (fun z w => |log ‖z-w‖|)

#print axioms weighted_tendsto
#print axioms subset_tendsto
end Sparse
end TraceRepulsion
