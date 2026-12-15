import CubicSplit
import CubicReal
import CubicQuadratic
import CubicHeight
import CubicPairs
import LocalReconstruction

/-! A cubic with no interval roots can be made exceptional by a
rational polynomial field. This is impossible in lower degrees.
For every orbit disjoint from the interval, a single integral detects
all strictly positive achievable deficits. -/
noncomputable section
open Real MeasureTheory Polynomial TraceRoots TraceNormalize ChebUnit
open SweepLimit SweepHeight SweepExceptional CubicKernel
open scoped Classical
namespace CubicMain

variable {p : P}

theorem criterion (hp : Factor p) (hn : ∀ x ∈ I, aeval (x:ℂ) p ≠ 0) {T : ℝ} (ht : 0 ≤ T) :
    (∃ Q : ℚ[X], T < deficit (fun z : ℂ => aeval z Q) p) ↔ T < -self p := by
  rw [← LocalReconstruction.orbit hp T]
  constructor
  · rintro ⟨F,hF,h⟩
    have hh := h.trans_le (LocalConverse.bound hp hn F hF)
    have hg := (lt_max_iff.mp hh).resolve_left ht.not_gt
    rw [self,neg_add,← neg_div]
    linarith
  intro h
  apply LocalExpose.lower hp hn T
  rw [self,neg_add,← neg_div] at h
  linarith

theorem threshold (hp : Factor p) (hn : ∀ x ∈ I, aeval (x:ℂ) p ≠ 0)
    (hs : self p < 0) :
    IsLUB (Set.range (fun Q : ℚ[X] => deficit (fun z : ℂ => aeval z Q) p)) (-self p) := by
  have hn' := criterion hp hn (neg_nonneg.mpr hs.le)
  constructor
  · rintro _ ⟨Q,rfl⟩
    exact le_of_not_gt fun h => lt_irrefl _ (hn'.mp ⟨Q,h⟩)
  intro r hr
  by_contra! hx
  have hm : max 0 r < -self p := max_lt (neg_pos.mpr hs) hx
  obtain ⟨Q,hQ⟩ := (criterion hp hn (le_max_left 0 r)).mpr hm
  exact hQ.not_ge ((hr ⟨Q,rfl⟩).trans (le_max_right _ _))

theorem small (hp : Factor p) (hn : ∀ x ∈ I, aeval (x:ℂ) p ≠ 0)
    (hd : p.natDegree ≤ 2) : 0 ≤ self p := by
  rcases CubicSplit.cases hp hd with h | ⟨hd',z,hr,hz⟩
  · apply CubicReal.nonneg hp hn
    intro z hz
    exact Complex.ext rfl (by rw [h z hz,Complex.ofReal_im])
  exact CubicQuadratic.nonneg hp hn hd' hr hz.ne'

theorem minimal (hp : Factor p) (hn : ∀ x ∈ I, aeval (x:ℂ) p ≠ 0)
    {F : ℂ → ℂ} (hF : Differentiable ℂ F) (hl : 0 < deficit F p) : 3 ≤ p.natDegree := by
  by_contra! hd
  have hs := small hp hn (by omega)
  have ht := (criterion hp hn le_rfl).mp
    ((LocalReconstruction.orbit hp 0).mp ⟨F,hF,hl⟩)
  linarith

theorem negative : self CubicRoots.p < 0 := by
  obtain ⟨s,z,hr,hs,ht,ha,hb,hc,hd⟩ := CubicRoots.roots
  rw [CubicKernel.formula CubicRoots.factor CubicRoots.avoid,hr,CubicRoots.degree,Nat.cast_ofNat]
  exact lt_of_le_of_lt
    (add_le_add (mul_le_mul_of_nonneg_left CubicHeight.upper (by norm_num : (0:ℝ) ≤ 2))
      (div_le_div_of_nonneg_right (CubicPairs.upper hs ht ha hb hc hd) (by norm_num)))
    CubicHeight.strict

theorem witness :
    ∃ p : P, Factor p ∧ p.natDegree = 3 ∧ p.discr = -23 ∧
      (∀ x ∈ I, aeval (x:ℂ) p ≠ 0) ∧
      ∃ Q : ℚ[X], 0 < deficit (fun z : ℂ => aeval z Q) p := by
  exact ⟨CubicRoots.p,CubicRoots.factor,CubicRoots.degree,CubicSplit.discr,CubicRoots.avoid,
    (criterion CubicRoots.factor CubicRoots.avoid le_rfl).mpr (neg_pos.mpr negative)⟩

#print axioms criterion
#print axioms threshold
#print axioms small
#print axioms minimal
#print axioms negative
#print axioms witness
end CubicMain
