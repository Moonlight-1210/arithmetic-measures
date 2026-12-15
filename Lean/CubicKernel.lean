import LocalConverse
import RadialExact

/-! Exact logarithmic self-test for a swept orbit without roots on
the interval. The double sum includes the full diagonal. -/
noncomputable section
open MeasureTheory Real Polynomial TraceRoots TraceNormalize ChebUnit
open SweepBase SweepHeight
open scoped Classical ComplexConjugate

namespace CubicKernel

def self (p : P) :=
  H p + (∫ x : ℝ, log ‖aeval (x:ℂ) p‖ ∂SweepMix.mix p SweepDisk.β) / p.natDegree

variable {p q : P} {z : ℂ}

lemma off (hn : ∀ x ∈ I, aeval (x:ℂ) p ≠ 0) (hz : z ∈ rootsOf p) : ‖u z‖ < 1 := by
  apply lt_of_le_of_ne (u_le z)
  intro he
  obtain ⟨x,hx,h⟩ := ChebBernstein.boundary he
  rw [J_u] at h
  exact hn x hx (h ▸ (mem_aroots.mp (Multiset.mem_toFinset.mp hz)).2)

lemma point (hz : ‖u z‖ < 1) (w : ℂ) :
    (∀ᵐ x : ℝ ∂SweepDisk.β z, (x:ℂ) ≠ w) ∧
    Integrable (fun x : ℝ => log ‖(x:ℂ)-w‖) (SweepDisk.β z) ∧
    (∫ x : ℝ, log ‖(x:ℂ)-w‖ ∂SweepDisk.β z) = G w + RadialBase.B 1 z w := by
  have he := RadialBase.disk_exact hz (u_ne w) (u_le w)
  rw [J_u, log_mul (by norm_num) (norm_ne_zero_iff.mpr (u_ne w))] at he
  refine ⟨he.1, he.2.1, he.2.2.trans ?_⟩
  rw [G, RadialBase.B, Complex.ofReal_one, one_mul, one_mul]
  ring

lemma polynomial (hz : ‖u z‖ < 1) (hq : Factor q) :
    Integrable (fun x : ℝ => log ‖aeval (x:ℂ) q‖) (SweepDisk.β z) ∧
    (∫ x : ℝ, log ‖aeval (x:ℂ) q‖ ∂SweepDisk.β z) =
      (logLead q + ∑ w ∈ rootsOf q, G w) + ∑ w ∈ rootsOf q, RadialBase.B 1 z w := by
  have hr : ∀ᵐ x : ℝ ∂SweepDisk.β z, (x:ℂ) ∉ rootsOf q := by
    have ha : ∀ᵐ x : ℝ ∂SweepDisk.β z, ∀ w ∈ rootsOf q, (x:ℂ) ≠ w :=
      (ae_ball_iff (rootsOf q).countable_toSet).mpr fun w _ => (point hz w).1
    exact ha.mono fun x hx h => hx x h rfl
  have he : (fun x : ℝ => log ‖aeval (x:ℂ) q‖) =ᵐ[SweepDisk.β z]
      (fun x => logLead q + ∑ w ∈ rootsOf q, log ‖(x:ℂ)-w‖) :=
    hr.mono fun x hx => (log_eval hq.irred.ne_zero hq.simple x hx).2
  have hi (w : ℂ) (_ : w ∈ rootsOf q) := (point hz w).2.1
  have hj := integrable_finsetSum (rootsOf q) hi
  refine ⟨((integrable_const _).add hj).congr he.symm,?_⟩
  rw [integral_congr_ae he, integral_add (integrable_const _) hj,
    integral_const, probReal_univ, one_smul, integral_finsetSum _ hi,
    Finset.sum_congr rfl (fun w _ => (point hz w).2.2), Finset.sum_add_distrib, add_assoc]

theorem mixed (hp : Factor p) (hn : ∀ x ∈ I, aeval (x:ℂ) p ≠ 0) (hq : Factor q) :
    (∫ x : ℝ, log ‖aeval (x:ℂ) q‖ ∂SweepMix.mix p SweepDisk.β) / q.natDegree =
      H q + (∑ z ∈ rootsOf p, ∑ w ∈ rootsOf q, RadialBase.B 1 z w) /
        ((p.natDegree:ℝ) * q.natDegree) := by
  have hi (z : ℂ) (hz : z ∈ rootsOf p) := (polynomial (off hn hz) hq).1
  rw [SweepMix.integral hp hi, Finset.sum_congr rfl (fun _ hz => (polynomial (off hn hz) hq).2),
    Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, count_roots hp.simple, add_div,
    mul_div_cancel_left₀ _ (ChebOrbit.pos hp).ne', add_div, div_div]
  rfl

theorem formula (hp : Factor p) (hn : ∀ x ∈ I, aeval (x:ℂ) p ≠ 0) :
    self p = 2 * H p +
      (∑ z ∈ rootsOf p, ∑ w ∈ rootsOf p, RadialBase.B 1 z w) / (p.natDegree:ℝ)^2 := by
  rw [self, mixed hp hn hp, sq, two_mul, add_assoc]

#print axioms off
#print axioms point
#print axioms polynomial
#print axioms mixed
#print axioms formula
end CubicKernel

