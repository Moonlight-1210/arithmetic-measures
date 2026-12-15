import TraceRate

/-!
The support bound precedes any finiteness or positivity assumption on the
self energy. The root condition is explicit since Lean evaluates log 0 to
zero. In the usual extended logarithm convention it is part of arithmeticity.
-/
noncomputable section
open MeasureTheory Real Filter Set TraceRoots TraceArcsine TraceMajorant TraceSupport
open TraceRate
open scoped Classical
namespace TraceTail

def offRoots (μ : Measure ℝ) : Prop :=
  ∀ p : P, p ≠ 0 → ∀ᵐ x : ℝ ∂μ, Polynomial.aeval (x:ℂ) p ≠ 0

def cutoff := 1 + 4*M₀ + 16*M₀^2

lemma M_pos : 0 < M₀ := by unfold M₀; positivity
lemma cutoff_pos : 0 < cutoff := by unfold cutoff; have := M_pos; positivity

lemma slack_lower {x : ℝ} (hx : cutoff < x) : M₀*(1+log (1+x)) ≤ x/2 := by
  have hx₀ := cutoff_pos.trans hx
  have hp := M_pos
  have hu := Real.log_le_self (show 0 ≤ (1+x)/(4*M₀) by positivity)
  rw [Real.log_div (by positivity) (by positivity)] at hu
  have h₁ := mul_le_mul_of_nonneg_left hu hp.le
  have h₂ := mul_le_mul_of_nonneg_left (Real.log_le_self (show 0 ≤ 4*M₀ by positivity)) hp.le
  have he : M₀ * ((1+x)/(4*M₀)) = (1+x)/4 := by field_simp
  rw [he] at h₁
  unfold cutoff at hx
  linarith

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {L : ℝ}

omit [IsProbabilityMeasure μ] in
lemma offRoots_of_diffuse [NullSingletonClass μ] : offRoots μ := by
  intro p hp
  have hn : μ (Complex.ofReal ⁻¹' (↑(rootsOf p) : Set ℂ)) = 0 :=
    ((rootsOf p).finite_toSet.preimage Complex.ofReal_injective.injOn).measure_zero μ
  apply ae_iff.mpr
  refine measure_mono_null ?_ hn
  intro x hx
  change (x:ℂ) ∈ rootsOf p
  rw [rootsOf,Multiset.mem_toFinset]
  exact Polynomial.mem_aroots.mpr ⟨hp,not_not.mp hx⟩

theorem finite_tail (hm : Arithmetic μ) (hr : offRoots μ)
    {A : Finset P} {a : P → ℝ} {b : ℝ} (ho : Ordinary A a b) :
    (∫ x : ℝ in Ioi cutoff, x ∂μ) ≤ 2*(mean μ - b) := by
  have he : ∀ᵐ x : ℝ ∂μ, regular A x :=
    (eventually_all_finset A).mpr (fun p hp => hr p (ho.nonzero p hp))
  obtain ⟨hi,hb⟩ := integrated_slack hm ho
  have h₁ : (Ioi cutoff).indicator (fun x : ℝ => x) ≤ᵐ[μ]
      (fun x : ℝ => 2*(x-dual A a b x)) := by
    filter_upwards [he,hm.nonnegative] with x hx hn
    by_cases h : x ∈ Ioi cutoff
    · rw [indicator_of_mem h]
      linarith [growth ho x hn hx,slack_lower (mem_Ioi.mp h)]
    rw [indicator_of_notMem h]
    linarith [closed_linear ho x hn hx]
  have ht := integral_mono_ae (hm.first.indicator measurableSet_Ioi) (hi.const_mul 2) h₁
  rw [integral_indicator measurableSet_Ioi,integral_const_mul] at ht
  exact ht.trans (mul_le_mul_of_nonneg_left hb (by norm_num))

theorem tail (h : SharpAt L) (hm : Arithmetic μ) (hr : offRoots μ) :
    (∫ x : ℝ in Ioi cutoff, x ∂μ) ≤ 2*(mean μ - L) := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨A,a,b,ho,_,_,_,hb⟩ := h (ε/2) (half_pos hε)
  linarith [finite_tail hm hr ho]

theorem weak_duality (h : SharpAt L) (hm : Arithmetic μ) (hr : offRoots μ) :
    L ≤ mean μ := by
  have he : 0 ≤ ∫ x : ℝ in Ioi cutoff, x ∂μ :=
    setIntegral_nonneg measurableSet_Ioi (fun _ hx => (cutoff_pos.trans hx).le)
  linarith [tail h hm hr]

theorem support_bound (h : SharpAt L) (hm : Arithmetic μ) (hr : offRoots μ)
    (hle : mean μ ≤ L) : μ.support ⊆ Icc 0 cutoff := by
  let g := (Ioi cutoff).indicator (fun x : ℝ => x)
  have hn : 0 ≤ᵐ[μ] g := by
    filter_upwards [hm.nonnegative] with x hx
    unfold g
    by_cases he : x ∈ Ioi cutoff
    · rw [indicator_of_mem he]; exact hx
    rw [indicator_of_notMem he]
    exact le_rfl
  have hj : Integrable g μ := hm.first.indicator measurableSet_Ioi
  have hz : (∫ x, g x ∂μ) = 0 := by
    apply le_antisymm _ (integral_nonneg_of_ae hn)
    rw [integral_indicator measurableSet_Ioi]
    linarith [tail h hm hr]
  have he := (integral_eq_zero_iff_of_nonneg_ae hn hj).mp hz
  apply Measure.support_subset_of_isClosed isClosed_Icc
  change ∀ᵐ x ∂μ, x ∈ Icc 0 cutoff
  filter_upwards [hm.nonnegative,he] with x hx he'
  refine ⟨hx,?_⟩
  by_contra! hv
  change g x = 0 at he'
  unfold g at he'
  rw [indicator_of_mem (mem_Ioi.mpr hv)] at he'
  exact (cutoff_pos.trans hv).ne' he'

theorem compact (h : SharpAt L) (hm : Arithmetic μ) (hr : offRoots μ)
    (hle : mean μ ≤ L) : IsCompact μ.support :=
  isCompact_Icc.of_isClosed_subset Measure.isClosed_support (support_bound h hm hr hle)

#print axioms tail
#print axioms weak_duality
#print axioms compact
end TraceTail
end

