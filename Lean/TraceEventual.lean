import TraceNormalizeValue
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-!
Uniform tail control along an asymptotically minimizing family.
Every fixed logarithmic test need hold only eventually. In particular
the rows may have atoms, even at algebraic integers of increasing degree.
-/
noncomputable section
open Real Filter MeasureTheory Set TraceRoots TraceMajorant TraceArcsine
open TraceRate TraceTail TraceNormalize
open scoped Topology Classical
namespace TraceEventual

structure Rows (μ : ℕ → ProbabilityMeasure ℝ) : Prop where
  nn : ∀ n, ∀ᵐ x : ℝ ∂(μ n : Measure ℝ), 0 ≤ x
  first : ∀ n, Integrable (fun x : ℝ => x) (μ n : Measure ℝ)
  tests : ∀ p : P, p ≠ 0 → ∀ᶠ n in atTop,
    (∀ᵐ x : ℝ ∂(μ n : Measure ℝ), Polynomial.aeval (x:ℂ) p ≠ 0) ∧
    Integrable (fun x : ℝ => log ‖Polynomial.aeval (x:ℂ) p‖) (μ n : Measure ℝ) ∧
    0 ≤ ∫ x : ℝ, log ‖Polynomial.aeval (x:ℂ) p‖ ∂(μ n : Measure ℝ)

variable {μ : ℕ → ProbabilityMeasure ℝ} {A : Finset P} {a : P → ℝ} {b : ℝ}

theorem Rows.finite_tail (h : Rows μ) (ho : Ordinary A a b) :
    ∀ᶠ n in atTop, (∫ x : ℝ in Ioi cutoff, x ∂(μ n : Measure ℝ)) ≤
      2 * (mean (μ n : Measure ℝ) - b) := by
  have hs : ∀ᶠ n in atTop, ∀ p ∈ A,
      (∀ᵐ x : ℝ ∂(μ n : Measure ℝ), Polynomial.aeval (x:ℂ) p ≠ 0) ∧
      Integrable (fun x : ℝ => log ‖Polynomial.aeval (x:ℂ) p‖) (μ n : Measure ℝ) ∧
      0 ≤ ∫ x : ℝ, log ‖Polynomial.aeval (x:ℂ) p‖ ∂(μ n : Measure ℝ) :=
    (eventually_all_finset A).mpr fun p hp => h.tests p (ho.nonzero p hp)
  filter_upwards [hs] with n hn
  let ν := (μ n : Measure ℝ)
  have he : ∀ᵐ x : ℝ ∂ν, regular A x :=
    (eventually_all_finset A).mpr fun p hp => (hn p hp).1
  let f (p : P) (x : ℝ) := a p * log ‖Polynomial.aeval (x:ℂ) p‖
  have hf (p : P) (hp : p ∈ A) : Integrable (f p) ν := (hn p hp).2.1.const_mul _
  have hsum := integrable_finsetSum A hf
  have hu : Integrable (fun x => b + ∑ p ∈ A, f p x) ν := (integrable_const (μ:=ν) b).add hsum
  have hi : Integrable (fun x : ℝ => x - dual A a b x) ν := (h.first n).sub hu
  have hb : (∫ x : ℝ, x - dual A a b x ∂ν) ≤ mean ν - b := by
    change (∫ x : ℝ, x - (b + ∑ p ∈ A, f p x) ∂ν) ≤ _
    rw [integral_sub (h.first n) hu,integral_add (integrable_const b) hsum,integral_const,
      integral_finsetSum A hf]
    simp only [probReal_univ,one_smul]
    apply sub_le_sub_left
    apply le_add_of_nonneg_right
    apply Finset.sum_nonneg
    intro p hp
    unfold f
    rw [integral_const_mul]
    exact mul_nonneg (ho.nonneg p hp) (hn p hp).2.2
  have h₁ : (Ioi cutoff).indicator (fun x : ℝ => x) ≤ᵐ[ν]
      (fun x : ℝ => 2*(x-dual A a b x)) := by
    filter_upwards [he,h.nn n] with x hx hnn
    by_cases hx' : x ∈ Ioi cutoff
    · rw [indicator_of_mem hx']
      linarith [growth ho x hnn hx,slack_lower (mem_Ioi.mp hx')]
    rw [indicator_of_notMem hx']
    linarith [closed_linear ho x hnn hx]
  have ht := integral_mono_ae ((h.first n).indicator measurableSet_Ioi) (hi.const_mul 2) h₁
  rw [integral_indicator measurableSet_Ioi,integral_const_mul] at ht
  exact ht.trans (mul_le_mul_of_nonneg_left hb (by norm_num))

theorem Rows.tail (h : Rows μ)
    (ht : Tendsto (fun n => TraceRate.mean (μ n : Measure ℝ)) atTop (𝓝 dualValue)) :
    Tendsto (fun n => ∫ x : ℝ in Set.Ioi TraceTail.cutoff, x ∂(μ n : Measure ℝ))
      atTop (𝓝 0) := by
  apply tendsto_order.2
  constructor
  · intro c hc
    apply Eventually.of_forall
    intro n
    exact hc.trans_le (setIntegral_nonneg measurableSet_Ioi
      (fun _ hx => (cutoff_pos.trans hx).le))
  intro c hc
  obtain ⟨A,a,b,ho,_,_,_,hb⟩ := dual_sup.sharp (c/4) (by positivity)
  have hv := ht.eventually (gt_mem_nhds (show dualValue < dualValue + c/4 by linarith))
  filter_upwards [h.finite_tail ho,hv] with n hn he
  change mean (μ n : Measure ℝ) < dualValue + c/4 at he
  linarith

#print axioms Rows.finite_tail
#print axioms Rows.tail
end TraceEventual
end
