import ChebExceptional
import ChebPair

/-!
The exact relation between a fixed polynomial test on an empirical law
and a normalized resultant. Nonvanishing is part of the finite formula,
so the logarithm is always evaluated on a strictly positive argument.
-/
noncomputable section
open Real MeasureTheory Filter Polynomial TraceRoots TraceNormalize ChebEmpirical
open scoped Classical
namespace ChebFixed

variable {R : P} {S : ℕ → P}

theorem resultant_at {T : P} (hR : Factor R) (hT : Factor T)
    (hallT : ChebUnit.InUnit T) (hne : T ≠ R) :
    Polynomial.resultant T R T.natDegree R.natDegree ≠ 0 ∧
    log |((Polynomial.resultant T R T.natDegree R.natDegree : ℤ):ℝ)| / T.natDegree =
      ChebExceptional.slack (law T hT : Measure ℝ) (ChebUnit.height T) R := by
  obtain ⟨hn, he⟩ := ChebPair.resultant_log hT hR hne
  have hval (z : ℂ) (hz : z ∈ rootsOf T) :
      log ‖aeval (z.re:ℂ) R‖ = logLead R + ∑ w ∈ rootsOf R, log ‖z-w‖ := by
    have hreal := (hallT z (by simpa [rootsOf] using hz)).1
    rw [← hreal]
    exact (log_eval hR.irred.ne_zero hR.simple z
      (Finset.disjoint_left.mp (hT.disjoint hR hne) hz)).2
  refine ⟨hn, ?_⟩
  rw [he, ChebExceptional.slack, ChebUnit.height, ChebPair.law_sum hT,
    Finset.sum_congr rfl hval, Finset.sum_add_distrib, Finset.sum_const,
    nsmul_eq_mul, count_roots hT.simple]
  ring

theorem resultant_ne (hR : Factor R) (hS : ∀ n, Factor (S n))
    (hinj : Function.Injective S) :
    ∀ᶠ n in atTop, Polynomial.resultant (S n) R (S n).natDegree R.natDegree ≠ 0 := by
  filter_upwards [eventually_not_dvd hS hinj hR.irred.ne_zero] with n hn
  exact (ChebPair.resultant_log (hS n) hR (fun h => hn (dvd_of_eq h))).1

theorem resultant (hR : Factor R) (_hall : ChebUnit.InUnit R)
    (hS : ∀ n, Factor (S n)) (hallS : ∀ n, ChebUnit.InUnit (S n))
    (hinj : Function.Injective S) :
    ∀ᶠ n in atTop,
      log |((Polynomial.resultant (S n) R (S n).natDegree R.natDegree : ℤ):ℝ)| /
        (S n).natDegree =
      ChebExceptional.slack (law (S n) (hS n) : Measure ℝ) (ChebUnit.height (S n)) R := by
  filter_upwards [eventually_not_dvd hS hinj hR.irred.ne_zero] with n hn
  exact (resultant_at hR (hS n) (hallS n) (fun h => hn (dvd_of_eq h))).2

#print axioms ChebFixed.resultant_at
#print axioms ChebFixed.resultant_ne
#print axioms ChebFixed.resultant
end ChebFixed

