import LocalBump
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Tactic.NormNum.IsSquare
import Mathlib.Tactic.ComputeDegree

/-! Total defect detects an orbit not contained in the interval. A
quadratic with roots on the two sides of 1 gives explicit mixed orbits. -/
noncomputable section
open Real TraceRoots TraceNormalize ChebUnit SweepBase Polynomial
open SweepTests (total total_nonneg)
open scoped Classical
namespace LocalMixed

theorem defect_zero (z : ℂ) :
    defect z = 0 ↔ z = (z.re:ℂ) ∧ z.re ∈ I := by
  constructor
  · intro hz
    unfold defect at hz
    have hu : ‖u z‖ = 1 := by nlinarith [norm_nonneg (u z)]
    obtain ⟨x,hx,he⟩ := ChebBernstein.boundary hu
    rw [J_u] at he
    simpa [he] using hx
  rintro ⟨he,hx⟩
  exact (congrArg defect he).trans (SweepMetric.defect_zero hx)

theorem total_zero (p : P) : total p = 0 ↔ InUnit p := by
  constructor
  · intro h z hz
    have hs : 0 ≤ (((p.aroots ℂ).erase z).map defect).sum :=
      Multiset.sum_nonneg (fun _ h => by
        obtain ⟨w,_,rfl⟩ := Multiset.mem_map.mp h
        exact defect_nonneg w)
    unfold total at h
    rw [← Multiset.cons_erase hz, Multiset.map_cons, Multiset.sum_cons] at h
    exact (defect_zero z).mp (by linarith [defect_nonneg z])
  intro h
  have he : (p.aroots ℂ).map defect = (p.aroots ℂ).map (fun _ => (0:ℝ)) :=
    Multiset.map_congr rfl fun z hz => (defect_zero z).mpr (h z hz)
  simp [total, he]

theorem total_pos_iff (p : P) : 0 < total p ↔ ¬ InUnit p := by
  rw [← total_zero]
  exact ⟨fun h => h.ne', fun h => lt_of_le_of_ne (total_nonneg p) (Ne.symm h)⟩

theorem total_pos {p : P} (hp : Factor p) {z : ℂ} (hz : aeval z p = 0)
    (hn : 1 < ‖z‖) : 0 < total p := by
  rw [total_pos_iff]
  intro hu
  obtain ⟨he,hx⟩ := hu z (mem_aroots.mpr ⟨hp.irred.ne_zero,hz⟩)
  rw [he, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hx.1] at hn
  exact hn.not_ge hx.2

def q : P := X^2 - C 3 * X + 1

theorem factor : Factor q := by
  have hd : q.natDegree = 2 := by unfold q; compute_degree!
  have hl : q.leadingCoeff = 1 := by rw [leadingCoeff, hd]; unfold q; compute_degree!
  refine ⟨?_, by rw [hd]; decide, by rw [hl]; decide⟩
  apply (IsPrimitive.Int.irreducible_iff_irreducible_map_cast
    (show q.Monic from hl).isPrimitive).mpr
  apply irreducible_of_degree_le_three_of_not_isRoot
  · rw [natDegree_map_eq_of_injective (Int.cast_injective (α := ℚ)), hd]
    decide
  intro x hx
  norm_num [IsRoot.def,q] at hx
  have hns : ¬ IsSquare (5 : ℚ) := by norm_num
  exact hns ⟨2*x-3, by linarith⟩

lemma root {x : ℝ} (h : x^2 - 3*x + 1 = 0) : aeval (x:ℂ) q = 0 := by
  simp only [q, map_add, map_sub, map_mul, map_pow, aeval_C, aeval_X, map_one]
  norm_num
  exact_mod_cast h

lemma inner : (3-sqrt 5)/2 ∈ I ∧ aeval (↑((3-sqrt 5)/2 : ℝ):ℂ) q = 0 := by
  have hs := Real.sq_sqrt (show (0:ℝ) ≤ 5 by norm_num)
  have hp := Real.sqrt_nonneg 5
  refine ⟨⟨by nlinarith,by nlinarith⟩,root ?_⟩
  linarith

theorem positive : 0 < total q := by
  have hs := Real.sq_sqrt (show (0:ℝ) ≤ 5 by norm_num)
  have hp := Real.sqrt_nonneg 5
  apply total_pos factor (z := (↑((3+sqrt 5)/2 : ℝ):ℂ)) (root (by linarith))
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  linarith

theorem witness (T : ℝ) :
    ∃ F : ℂ → ℂ, Differentiable ℂ F ∧ SweepExceptional.Low F q ∧
      T < SweepExceptional.deficit F q ∧ 0 < total q := by
  obtain ⟨F,hF,h⟩ := LocalBump.force factor inner.1 inner.2 (max 0 T)
  exact ⟨F,hF,⟨factor,(le_max_left _ _).trans_lt h⟩,(le_max_right _ _).trans_lt h,positive⟩

#print axioms total_pos_iff
#print axioms total_pos
#print axioms factor
#print axioms positive
#print axioms witness
end LocalMixed

