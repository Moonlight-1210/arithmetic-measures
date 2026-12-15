import ChebUnit

/-! Powers of the triangular kernel on the real unit interval. -/
noncomputable section
open MeasureTheory
namespace HatPositive

def k (p : ℝ × ℝ) : ℝ := 1 - |p.1-p.2|

def avg (μ ν : Measure ℝ) (n : ℕ) : ℝ := ∫ p, (k p)^n ∂μ.prod ν

def diff (μ ν : Measure ℝ) (n : ℕ) : ℝ := avg μ μ n + avg ν ν n - 2 * avg μ ν n

end HatPositive
