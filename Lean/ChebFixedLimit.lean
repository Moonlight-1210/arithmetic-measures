import ChebFixed
import ChebActiveLimit
import ChebAggregate

/-!
Asymptotic equality in the individual integer resultant tests at each
fixed exceptional orbit, normalized solely by the degree of the moving
polynomial. No choice of a common subsequence is necessary.
-/
noncomputable section
open Real Filter Polynomial MeasureTheory TraceNormalize TraceRoots ChebUnit
open scoped Classical Topology
namespace ChebExceptional

variable {F : ℂ → ℂ} {R : P} {S : ℕ → P}

theorem fixed (hF : Differentiable ℂ F) (hR : Low F R)
    (hS : ∀ n, Factor (S n)) (hall : ∀ n, InUnit (S n)) (hinj : Function.Injective S)
    (ht : Tendsto (fun n => orbitValue F (S n)) atTop (𝓝 (ChebUnit.value F))) :
    (∀ᶠ n in atTop, Polynomial.resultant (S n) R (S n).natDegree R.natDegree ≠ 0) ∧
    Tendsto (fun n => log |((Polynomial.resultant (S n) R (S n).natDegree R.natDegree : ℤ):ℝ)|
      / (S n).natDegree) atTop (𝓝 0) := by
  obtain ⟨μ,H,hμ⟩ := attaining_probability hF
  have hr : ChebPass.Rows (fun n => ChebEmpirical.law (S n) (hS n)) (fun n => height (S n)) :=
    ⟨fun n => ChebEmpirical.support (hS n) (hall n),ChebEmpirical.tests hS hall hinj⟩
  have he := ChebActiveLimit.zero hF hμ hr
    (ht.congr' (Eventually.of_forall fun n => (orbit_objective F (hS n)).symm)) hR
  exact ⟨ChebFixed.resultant_ne hR.factor hS hinj,
    he.congr' ((ChebFixed.resultant hR.factor hR.inside hS hall hinj).mono (fun _ h => h.symm))⟩

theorem fixed_unweighted (hR : Low (fun _ => 0) R)
    (hS : ∀ n, Factor (S n)) (hall : ∀ n, InUnit (S n)) (hinj : Function.Injective S)
    (ht : Tendsto (fun n => height (S n)) atTop (𝓝 (ChebValue.value I))) :
    Tendsto (fun n => log |((Polynomial.resultant (S n) R (S n).natDegree R.natDegree : ℤ):ℝ)|
      / (S n).natDegree) atTop (𝓝 0) := by
  have hF : Differentiable ℂ (fun _ : ℂ => (0:ℂ)) := differentiable_const _
  apply (fixed hF hR hS hall hinj _).2
  rw [value_zero]
  exact ht.congr' (Eventually.of_forall fun n => by simp [height,orbitValue,ChebStability.field])

#print axioms fixed
#print axioms fixed_unweighted
end ChebExceptional
end
