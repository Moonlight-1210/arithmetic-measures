import CubicKernel
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-! A real-rooted integral polynomial with no roots on the interval
has absolute value at least one there. Its swept self-test is nonnegative. -/
noncomputable section
open Real Polynomial TraceRoots TraceNormalize ChebUnit MeasureTheory
open scoped Classical
namespace CubicReal

lemma line {x a : ℝ} (hx : x ∈ I) (ha : a ∉ I) :
    (1-x)*log ‖((0:ℝ):ℂ)-(a:ℂ)‖ + x*log ‖((1:ℝ):ℂ)-(a:ℂ)‖ ≤
      log ‖(x:ℂ)-(a:ℂ)‖ := by
  simp only [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, Real.log_abs]
  have he : (1-x) • (0-a) + x • (1-a) = x-a := by simp only [smul_eq_mul]; ring
  have ht : (1-x)+x=1 := by ring
  rcases lt_or_ge a 0 with h|h
  · have hh := strictConcaveOn_log_Ioi.concaveOn.2
      (show 0 < 0-a by linarith) (show 0 < 1-a by linarith)
      (sub_nonneg.mpr hx.2) hx.1 ht
    rwa [he, smul_eq_mul, smul_eq_mul] at hh
  have h' : 1 < a := lt_of_not_ge fun h' => ha ⟨h,h'⟩
  have hh := strictConcaveOn_log_Iio.concaveOn.2
    (show 0-a < 0 by linarith) (show 1-a < 0 by linarith)
    (sub_nonneg.mpr hx.2) hx.1 ht
  rwa [he, smul_eq_mul, smul_eq_mul] at hh

variable {p : P}

lemma endpoint (n : ℤ) (hn : aeval (↑(n:ℝ):ℂ) p ≠ 0) :
    0 ≤ log ‖aeval (↑(n:ℝ):ℂ) p‖ := by
  have he : aeval (↑(n:ℝ):ℂ) p = ((p.eval n : ℤ):ℂ) := by
    rw [Complex.ofReal_intCast]
    exact @aeval_algebraMap_apply_eq_algebraMap_eval ℤ ℂ _ _ _ n p
  rw [he] at hn ⊢
  rw [Complex.norm_intCast]
  apply Real.log_nonneg
  exact_mod_cast Int.one_le_abs (Int.cast_ne_zero.mp hn)

theorem point (hp : Factor p) (hn : ∀ x ∈ I, aeval (x:ℂ) p ≠ 0)
    (hr : ∀ z ∈ rootsOf p, z = (z.re:ℂ)) {x : ℝ} (hx : x ∈ I) :
    0 ≤ log ‖aeval (x:ℂ) p‖ := by
  have he (y : ℝ) (hy : y ∈ I) : log ‖aeval (y:ℂ) p‖ =
      logLead p + ∑ z ∈ rootsOf p, log ‖(y:ℂ)-z‖ :=
    (log_eval hp.irred.ne_zero hp.simple y
      (fun h => hn y hy (mem_aroots.mp (Multiset.mem_toFinset.mp h)).2)).2
  have hl (z : ℂ) (hz : z ∈ rootsOf p) :
      (1-x)*log ‖((0:ℝ):ℂ)-z‖ + x*log ‖((1:ℝ):ℂ)-z‖ ≤ log ‖(x:ℂ)-z‖ := by
    have h : z.re ∉ I := by
      intro h
      apply hn z.re h
      rw [← hr z hz]
      exact (mem_aroots.mp (Multiset.mem_toFinset.mp hz)).2
    rw [hr z hz]
    exact line hx h
  have h₀ : 0 ≤ log ‖aeval (↑(0:ℝ):ℂ) p‖ := by
    simpa only [Int.cast_zero] using endpoint (p:=p) 0 (hn _ (by simp [I]))
  have h₁ : 0 ≤ log ‖aeval (↑(1:ℝ):ℂ) p‖ := by
    simpa only [Int.cast_one] using endpoint (p:=p) 1 (hn _ (by simp [I]))
  rw [he 0 (by simp [I])] at h₀
  rw [he 1 (by simp [I])] at h₁
  rw [he x hx]
  have hu := Finset.sum_le_sum hl
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hu
  linarith [mul_nonneg (sub_nonneg.mpr hx.2) h₀, mul_nonneg hx.1 h₁]

theorem nonneg (hp : Factor p) (hn : ∀ x ∈ I, aeval (x:ℂ) p ≠ 0)
    (hr : ∀ z ∈ rootsOf p, z = (z.re:ℂ)) : 0 ≤ CubicKernel.self p := by
  have ha : ∀ᵐ x : ℝ ∂SweepMix.mix p SweepDisk.β, x ∈ I :=
    Filter.mem_of_superset Measure.support_mem_ae (SweepMix.support hp SweepDisk.support)
  exact add_nonneg (SweepHeight.nonneg hp) (div_nonneg
    (integral_nonneg_of_ae (ha.mono fun _ hx => point hp hn hr hx)) (Nat.cast_nonneg _))

theorem not_low (hp : Factor p) (hn : ∀ x ∈ I, aeval (x:ℂ) p ≠ 0)
    (hr : ∀ z ∈ rootsOf p, z = (z.re:ℂ)) {F : ℂ → ℂ}
    (hF : Differentiable ℂ F) : ¬ SweepExceptional.Low F p := by
  have hs := nonneg hp hn hr
  unfold CubicKernel.self at hs
  have hb := LocalConverse.bound hp hn F hF
  rw [neg_div, max_eq_left (by linarith)] at hb
  exact fun h => h.pos.not_ge hb

#print axioms not_low
#print axioms line
#print axioms endpoint
#print axioms point
#print axioms nonneg
end CubicReal
