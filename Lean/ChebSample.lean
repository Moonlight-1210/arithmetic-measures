import ChebAnchor
import ChebRadius
import ChebResidue

/-! A simultaneous lower bound on the slope and the product of
normalized distances. No restriction on the polynomial part or
on the multiplicities of the poles is needed. -/
noncomputable section
open Real Finset Polynomial ChebAnchor
open scoped Classical

namespace ChebSample

variable {ι : Type*} {s : Finset ι} {w : ι → ℂ} {a : ι → ℝ} {G : ℂ[X]} {R B : ℝ}

/-- A single point works for the slope and all pole factors.
Here the subtracted function may be any entire function. -/
theorem analytic {g : ℂ → ℂ} (hg : Differentiable ℂ g)
    (ha : ∀ i ∈ s, 0 ≤ a i) (hR : 1 ≤ R)
    (hm : (1:ℝ)/4 ≤ ∑ i ∈ s.filter (fun i => ‖w i‖ < R), a i) :
    ∃ z : ℂ, ‖z‖ ≤ 2*R ∧ (∀ i ∈ s, z ≠ w i) ∧
      1/(8*R) ≤ ‖(∑ i ∈ s, (a i : ℂ) / (z - w i)) - g z‖ ∧
      -log 16 * s.card ≤ ∑ i ∈ s, log (‖z-w i‖ / max 1 ‖w i‖) := by
  obtain ⟨r,hr,havoid,_,hcircle⟩ := ChebRadius.exists_radius s w hR
  have hp : 0 < R := one_pos.trans_le hR
  obtain ⟨z,hz,he⟩ := ChebResidue.anchor_sub s w a (hp.trans_le hr.1)
    (fun i hi => (havoid i hi).symm) g hg.diffContOnCl
  have hc := hcircle z hz
  refine ⟨z,hz.le.trans hr.2,hc.1,?_,hc.2.1⟩
  have hsub : s.filter (fun i => ‖w i‖ < R) ⊆ s.filter (fun i => ‖w i‖ < r) := by
    intro i hi
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨h₁,h₂.trans_le hr.1⟩
  have hu := hm.trans ((sum_le_sum_of_subset_of_nonneg hsub
    (fun i hi _ => ha i (mem_filter.mp hi).1)).trans he)
  rw [norm_mul,hz] at hu
  rw [div_le_iff₀ (by positivity)]
  have hl := hu.trans (mul_le_mul_of_nonneg_right hr.2 (norm_nonneg _))
  linarith

/-- A quarter of total unit mass inside the chosen disk suffices. -/
theorem local_mass (ha : ∀ i ∈ s, 0 ≤ a i) (hR : 1 ≤ R)
    (hm : (1:ℝ)/4 ≤ ∑ i ∈ s.filter (fun i => ‖w i‖ < R), a i) :
    Sample s w a G R :=
  analytic G.differentiable ha hR hm

/-- A logarithmic first moment bounds the mass on and outside the circle.
The inside inequality is strict, as required by the residue formula. -/
lemma mass_of_height (ha : ∀ i ∈ s, 0 ≤ a i)
    (hm : (1:ℝ)/2 ≤ ∑ i ∈ s, a i)
    (hb : ∑ i ∈ s, a i * log (max 1 ‖w i‖) ≤ B)
    (hR : 1 < R) (hB : 4*B ≤ log R) :
    (1:ℝ)/4 ≤ ∑ i ∈ s.filter (fun i => ‖w i‖ < R), a i := by
  let t := s.filter fun i => ‖w i‖ < R
  have hsub : t ⊆ s := filter_subset _ _
  have ht : (∑ i ∈ s \ t, a i) * log R ≤ B := by
    rw [Finset.sum_mul]
    refine le_trans ?_ hb
    have hn (i) (hi : i ∈ s) (_ : i ∉ s \ t) : 0 ≤ a i * log (max 1 ‖w i‖) :=
      mul_nonneg (ha _ hi) (log_nonneg (le_max_left _ _))
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg sdiff_subset hn)
    refine sum_le_sum fun i hi => ?_
    obtain ⟨his,hit⟩ := mem_sdiff.mp hi
    have hw : R ≤ ‖w i‖ := le_of_not_gt fun hh => hit (mem_filter.mpr ⟨his,hh⟩)
    exact mul_le_mul_of_nonneg_left (log_le_log (one_pos.trans hR)
      (hw.trans (le_max_right _ _))) (ha i his)
  have hu : (∑ i ∈ s \ t, a i) ≤ (1:ℝ)/4 :=
    le_of_mul_le_mul_right (by linarith) (log_pos hR)
  rw [← sum_sdiff hsub] at hm
  change (1:ℝ)/4 ≤ ∑ i ∈ t, a i
  linarith

theorem height (ha : ∀ i ∈ s, 0 ≤ a i) (hm : (1:ℝ)/2 ≤ ∑ i ∈ s, a i)
    (hb : ∑ i ∈ s, a i * log (max 1 ‖w i‖) ≤ B)
    (hR : 1 < R) (hB : 4*B ≤ log R) : Sample s w a G R :=
  local_mass ha hR.le (mass_of_height ha hm hb hR hB)

theorem of_height (ha : ∀ i ∈ s, 0 ≤ a i) (hm : (1:ℝ)/2 ≤ ∑ i ∈ s, a i)
    (hb : ∑ i ∈ s, a i * log (max 1 ‖w i‖) ≤ B) :
    Sample s w a G (max 1 (exp (4*B+1))) := by
  have hB : 0 ≤ B := (sum_nonneg (s:=s) (fun i hi => mul_nonneg
    (ha i hi) (log_nonneg (le_max_left (1:ℝ) ‖w i‖)))).trans hb
  have hR : 1 < exp (4*B+1) := one_lt_exp_iff.mpr (by linarith)
  rw [max_eq_right hR.le]
  exact height ha hm hb hR (by rw [log_exp]; linarith)

#print axioms analytic
#print axioms local_mass
#print axioms mass_of_height
#print axioms height
#print axioms of_height

end ChebSample
