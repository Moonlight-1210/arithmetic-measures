import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

/-!
A finite weighted sum of logarithms of real polynomials cannot be an affine
function of slope one on an uncountable subset of the real line.
The derivative is a proper rational function, including for complex roots.
-/
open Polynomial Filter
open scoped Topology
namespace TraceBarrier
variable {ι : Type*}

/-- Write the derivative of a finite logarithmic potential as a proper fraction. -/
theorem proper_derivative (s : Finset ι) (Q : ι → ℝ[X]) (a : ι → ℝ)
    (hQ : ∀ i ∈ s, Q i ≠ 0) :
    ∃ p q : ℝ[X], p.degree < q.degree ∧ ∀ x : ℝ, (∀ i ∈ s, (Q i).eval x ≠ 0) →
      q.eval x ≠ 0 ∧ HasDerivAt
        (fun y => ∑ i ∈ s, a i * Real.log |(Q i).eval y|) (p.eval x / q.eval x) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨0, 1, by simp, ?_⟩
    intro x _
    simp
    exact hasDerivAt_const _ _
  | @insert i s hi ih =>
    have hQi := hQ i (Finset.mem_insert_self _ _)
    obtain ⟨p, q, hdeg, hpq⟩ := ih (fun j hj => hQ j (Finset.mem_insert_of_mem hj))
    have hq : q.degree ≠ ⊥ := ne_bot_of_gt hdeg
    have hD : (C (a i) * derivative (Q i)).degree < (Q i).degree := by
      by_cases ha : a i = 0
      · rw [ha, map_zero, zero_mul, degree_zero]
        exact bot_lt_iff_ne_bot.mpr (degree_ne_bot.mpr hQi)
      · rw [degree_C_mul ha]
        exact degree_derivative_lt hQi
    refine ⟨C (a i) * derivative (Q i) * q + Q i * p, Q i * q, ?_, ?_⟩
    · apply (degree_add_le _ _).trans_lt
      rw [degree_mul (p := C (a i) * derivative (Q i)) (q := q),
        degree_mul (p := Q i) (q := p), degree_mul (p := Q i) (q := q)]
      exact max_lt (WithBot.add_lt_add_right hq hD)
        (WithBot.add_lt_add_left (degree_ne_bot.mpr hQi) hdeg)
    intro x hx
    have hi' := hx i (Finset.mem_insert_self _ _)
    obtain ⟨hq', hpq'⟩ := hpq x (fun j hj => hx j (Finset.mem_insert_of_mem hj))
    refine ⟨by rw [eval_mul]; exact mul_ne_zero hi' hq', ?_⟩
    have h := ((((Q i).hasDerivAt x).log hi').const_mul (a i)).add hpq'
    simp only [Finset.sum_insert hi, Real.log_abs, eval_mul, eval_add, eval_C] at h ⊢
    convert h using 1 <;> first | rfl | field_simp

/-- The set of regular contact points is at most countable. -/
theorem no_log_contact (s : Finset ι) (Q : ι → ℝ[X]) (a : ι → ℝ) (b : ℝ)
    (K : Set ℝ) (hinf : ¬ K.Countable)
    (hQ : ∀ x ∈ K, ∀ i ∈ s, (Q i).eval x ≠ 0)
    (heq : ∀ x ∈ K, x = b + ∑ i ∈ s, a i * Real.log |(Q i).eval x|) : False := by
  have hin : K.Infinite := fun h => hinf h.countable
  let L := {x | x ∈ K ∧ AccPt x (𝓟 K)}
  have hL : L.Infinite := by
    let D := K \ L
    have : DiscreteTopology D := by
      refine discreteTopology_of_noAccPts ?_
      intro x hx ha
      exact hx.2 ⟨hx.1, ha.mono (principal_mono.mpr Set.sdiff_subset)⟩
    have hd : D.Countable := Set.countable_coe_iff.mp
      (TopologicalSpace.separableSpace_iff_countable.mp inferInstance)
    intro h
    apply hinf
    exact (hd.union h.countable).mono (fun x hx => by
      by_cases hl : x ∈ L
      · exact Or.inr hl
      · exact Or.inl ⟨hx, hl⟩)
  obtain ⟨x₀, hx₀⟩ := hin.nonempty
  have hn : ∀ i ∈ s, Q i ≠ 0 := by
    intro i hi h
    simpa [h] using hQ x₀ hx₀ i hi
  obtain ⟨p, q, hdeg, hpq⟩ := proper_derivative s Q a hn
  have hsame : p = q := by
    apply p.eq_of_infinite_eval_eq q
    refine hL.mono ?_
    rintro x ⟨hx, hacc⟩
    obtain ⟨hq, hd⟩ := hpq x (hQ x hx)
    have hu : UniqueDiffWithinAt ℝ K x := hacc.uniqueDiffWithinAt
    have he : ∀ y ∈ K, y - b = ∑ i ∈ s, a i * Real.log |(Q i).eval y| := by
      intro y hy
      exact sub_eq_iff_eq_add.mpr ((heq y hy).trans (add_comm _ _))
    have h₁ : HasDerivWithinAt (fun y => y - b) (p.eval x / q.eval x) K x :=
      hd.hasDerivWithinAt.congr he (he x hx)
    have h₂ : HasDerivWithinAt (fun y => y - b) 1 K x :=
      ((hasDerivAt_id' x).sub_const b).hasDerivWithinAt
    exact (div_eq_one_iff_eq hq).mp ((h₁.derivWithin hu).symm.trans (h₂.derivWithin hu))
  exact (ne_of_lt hdeg) (congrArg degree hsame)

open MeasureTheory
theorem no_ae_log_contact (s : Finset ι) (Q : ι → ℝ[X]) (a : ι → ℝ) (b : ℝ)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (hQ : ∀ᵐ x ∂μ, ∀ i ∈ s, (Q i).eval x ≠ 0)
    (heq : ∀ᵐ x ∂μ, x = b + ∑ i ∈ s, a i * Real.log |(Q i).eval x|) : False := by
  let K := {x | (∀ i ∈ s, (Q i).eval x ≠ 0) ∧
    x = b + ∑ i ∈ s, a i * Real.log |(Q i).eval x|}
  have hfull : ∀ᵐ x ∂μ, x ∈ K := hQ.and heq
  have hunc : ¬K.Countable := by
    intro h
    have hzero : ∀ᵐ x ∂μ, x ∉ K := by
      rw [ae_iff]
      simpa using h.measure_zero μ
    obtain ⟨x, hx, hx'⟩ := (hfull.and hzero).exists
    exact hx' hx
  exact no_log_contact s Q a b K hunc (fun _ hx => hx.1) (fun _ hx => hx.2)

#print axioms no_ae_log_contact
end TraceBarrier

