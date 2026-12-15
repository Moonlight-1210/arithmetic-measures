import ChebUnit
import SweepKernel

/-!
Balayage of a finite complex point onto the real unit interval. The
singular integral identity is restricted to distinct points. Its
truncated version retains the quantitative Green-kernel improvement.
-/
noncomputable section
open MeasureTheory Real ChebBernstein SweepBase
open scoped Classical ComplexConjugate
namespace SweepDisk

def β (z : ℂ) : Measure ℝ := SweepInterval.β (u z)

instance probability (z : ℂ) : IsProbabilityMeasure (β z) :=
  inferInstanceAs (IsProbabilityMeasure (SweepInterval.β (u z)))

theorem support (z : ℂ) : (β z).support ⊆ ChebUnit.I :=
  SweepInterval.support (u z)

theorem ae_interval (z : ℂ) : ∀ᵐ x ∂β z, x ∈ ChebUnit.I :=
  SweepInterval.ae_interval (u z)

theorem boundary {z : ℂ} (h : ‖u z‖ = 1) : β z = Measure.dirac z.re := by
  rw [β, SweepInterval.boundary_dirac h, J_u]

variable {z w : ℂ}

theorem potential (h : z ≠ w) :
    (∀ᵐ x : ℝ ∂β z, (x:ℂ) ≠ w) ∧
    Integrable (fun x : ℝ => log ‖(x:ℂ) - w‖) (β z) ∧
    (∫ x : ℝ, log ‖(x:ℂ) - w‖ ∂β z) =
      log ‖1 - conj (u z) * u w‖ + log ‖1 - u z*u w‖ - log (4*‖u w‖) := by
  have he := SweepInterval.potential (u_ne z) (u_le z) (u_ne w) (u_le w)
    (by rwa [J_u, J_u])
  rwa [J_u] at he

theorem strengthened (h : z ≠ w) :
    log ‖z-w‖ - G z + defect z*defect w/8 ≤
      ∫ x : ℝ, log ‖(x:ℂ) - w‖ ∂β z :=
  (SweepKernel.mobius h).trans_eq (potential h).2.2.symm

theorem unclipped (h : z ≠ w) :
    (∀ᵐ x : ℝ ∂β z, (x:ℂ) ≠ w) ∧
    Integrable (fun x : ℝ => log ‖(x:ℂ) - w‖) (β z) ∧
    log ‖z-w‖ - G z ≤ ∫ x : ℝ, log ‖(x:ℂ) - w‖ ∂β z := by
  obtain ⟨ha, hi, _⟩ := potential h
  refine ⟨ha, hi, (le_add_of_nonneg_right ?_).trans (strengthened h)⟩
  exact div_nonneg (mul_nonneg (defect_nonneg _) (defect_nonneg _)) (by norm_num)

theorem truncated (h : z ≠ w) (n : ℕ) :
    log ‖z-w‖ - G z + defect z*defect w/8 ≤
      ∫ x : ℝ, log (max (exp (-(n:ℝ))) ‖(x:ℂ) - w‖) ∂β z := by
  have he := SweepInterval.truncated (u_ne z) (u_le z) (u_ne w) (u_le w)
    (by rwa [J_u, J_u]) n
  rw [J_u] at he
  exact (SweepKernel.mobius h).trans he

#print axioms SweepDisk.probability
#print axioms SweepDisk.support
#print axioms SweepDisk.potential
#print axioms SweepDisk.strengthened
#print axioms SweepDisk.unclipped
#print axioms SweepDisk.truncated
end SweepDisk

