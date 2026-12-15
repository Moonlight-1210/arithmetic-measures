import SweepDisk

/-! Radially regularized interval balayage and its symmetric kernel. -/
noncomputable section
open Real MeasureTheory SweepBase
open scoped Classical ComplexConjugate
namespace RadialBase

def ν (r : ℝ) (z : ℂ) := SweepInterval.β ((r:ℂ) * u z)

instance probability (r : ℝ) (z : ℂ) : IsProbabilityMeasure (ν r z) :=
  inferInstanceAs (IsProbabilityMeasure (SweepInterval.β ((r:ℂ) * u z)))

theorem support (r : ℝ) (z : ℂ) : (ν r z).support ⊆ ChebUnit.I :=
  SweepInterval.support _

theorem ae_interval (r : ℝ) (z : ℂ) : ∀ᵐ x ∂ν r z, x ∈ ChebUnit.I :=
  SweepInterval.ae_interval _

def B (r : ℝ) (z w : ℂ) :=
  log ‖1 - (r:ℂ) * conj (u z) * u w‖ + log ‖1 - (r:ℂ) * u z * u w‖ - log 4

#print axioms RadialBase.probability
#print axioms RadialBase.support
end RadialBase

