import ChebLimit
import ChebOrbit

/-!
A low orbit forces a positive coefficient in a normalized weighted dual.
In the self-interaction, exactly one distance per conjugate is replaced
by the truncation scale. The discriminant term is kept in the sharper
form of the result.
-/
noncomputable section
open Real Polynomial TraceRoots TraceNormalize ChebUnit ChebStability
open scoped Classical
namespace ChebObstruction

variable {R p : P} {B : Block} {F : ℂ → ℂ} {t C b : ℝ}

/-- The diagonal charge summed over the roots of R. -/
def charge (R : P) (t : ℝ) : ℝ :=
  (R.natDegree:ℝ) * (2*log (1/t)) - (log |(R.discr:ℝ)| + 2*logLead R)

lemma self_bound (hR : Factor R) (ht : 0 < t) :
    -(charge R t) ≤ (R.natDegree:ℝ) * logLead R + ∑ z ∈ rootsOf R, truncated R z t := by
  have h (z : ℂ) (hz : z ∈ rootsOf R) :
      logLead R + (∑ w ∈ rootsOf R, log ‖z-w‖) - 2*log (1/t) ≤ truncated R z t := by
    have hr := regularValue_le R hR.irred.ne_zero hR.simple z t ht
    have he := (mem_aroots.mp (by simpa [rootsOf] using hz : z ∈ R.aroots ℂ)).2
    rw [regularValue, if_pos he, (log_deriv hR.irred.ne_zero hR.simple z hz).2] at hr
    exact hr
  have hh := Finset.sum_le_sum h
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const,
    nsmul_eq_mul, nsmul_eq_mul, count_roots hR.simple] at hh
  rw [charge, ChebOrbit.log_discr hR]
  linarith

lemma single_bound (hR : Factor R) (hp : Factor p) (ht : 0 < t) :
    (if p = R then -(charge R t) else 0) ≤
      (p.natDegree:ℝ) * logLead R + ∑ z ∈ rootsOf R, truncated p z t := by
  by_cases he : p = R
  · subst p
    rw [if_pos rfl]
    exact self_bound hR ht
  rw [if_neg he]
  have hn (z : ℂ) (hz : z ∈ rootsOf R) : aeval z p ≠ 0 :=
    (log_eval hp.irred.ne_zero hp.simple z
      (Finset.disjoint_left.mp (hR.disjoint hp (Ne.symm he)) hz)).1
  apply (resultant_bound R p p.natDegree le_rfl hR.irred.ne_zero hR.simple hn).trans
  refine add_le_add le_rfl (Finset.sum_le_sum fun z hz => ?_)
  have hr := regularValue_le p hp.irred.ne_zero hp.simple z t ht
  rwa [regularValue, if_neg (hn z hz)] at hr

lemma block_bound (hm : TraceBridge.mass B.s B.w = 1) (hR : Factor R) (ht : 0 < t) :
    -(charge R t) * B.w R ≤
      logLead R + ∑ z ∈ rootsOf R, ∑ p ∈ B.s, B.w p * truncated p z t := by
  have hh (p : P) (hp : p ∈ B.s) :
      (if p = R then -(charge R t) * B.w p else 0) ≤
        (B.w p * p.natDegree) * logLead R + ∑ z ∈ rootsOf R, B.w p * truncated p z t := by
    have hl := mul_le_mul_of_nonneg_left (single_bound hR (B.factor p hp) ht) (B.nonneg p)
    rw [mul_add, Finset.mul_sum, ← mul_assoc, mul_ite, mul_zero, mul_comm (B.w p) (-_)] at hl
    exact hl
  have hi := Finset.sum_le_sum hh
  rw [Finset.sum_ite_eq', Finset.sum_add_distrib, ← Finset.sum_mul] at hi
  unfold TraceBridge.mass at hm
  rw [hm, one_mul, Finset.sum_comm (s:=B.s)] at hi
  by_cases h : R ∈ B.s
  · rwa [if_pos h] at hi
  rw [B.outside R h, mul_zero]
  rwa [if_neg h] at hi

/-- Exact self-interaction correction for the normalized orbit value. -/
theorem forced_exact (hm : TraceBridge.mass B.s B.w = 1) (hR : Factor R)
    (hall : InUnit R) (ht : 0 < t)
    (hcut : ∀ x ∈ ChebUnit.I, ∑ p ∈ B.s, B.w p * truncated p x t ≤ field F x - b + C*t) :
    b - orbitValue F R - C*t ≤
      (2*log (1/t) - (log |(R.discr:ℝ)| + 2*logLead R)/R.natDegree) * B.w R := by
  have hh (z : ℂ) (hz : z ∈ rootsOf R) :
      ∑ p ∈ B.s, B.w p * truncated p z t ≤ field F z.re - b + C*t := by
    obtain ⟨he, hx⟩ := hall z (by simpa [rootsOf] using hz)
    have hu := hcut z.re hx
    rw [← he] at hu
    exact hu
  have hu := Finset.sum_le_sum hh
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.sum_const,
    nsmul_eq_mul, nsmul_eq_mul, count_roots hR.simple,
    sum_roots hR.simple (fun z => field F z.re)] at hu
  have hl := block_bound hm hR ht
  unfold charge at hl
  have hd := ChebOrbit.pos hR
  unfold orbitValue
  field_simp
  linarith

theorem forced (hm : TraceBridge.mass B.s B.w = 1) (hR : Factor R)
    (hall : InUnit R) (ht : 0 < t) (_ht1 : t ≤ 1)
    (hcut : ∀ x ∈ ChebUnit.I, ∑ p ∈ B.s, B.w p * truncated p x t ≤ field F x - b + C*t) :
    b - orbitValue F R - C*t ≤ 2 * log (1/t) * B.w R := by
  have hd : 0 ≤ log |(R.discr:ℝ)| := log_nonneg (by
    exact_mod_cast Int.one_le_abs (ChebOrbit.discr_ne hR))
  have hl := TraceArcsine.lead_nonneg hR.irred.ne_zero
  exact (forced_exact hm hR hall ht hcut).trans
    (mul_le_mul_of_nonneg_right (sub_le_self _ (by positivity)) (B.nonneg R))

#print axioms ChebObstruction.forced_exact
#print axioms ChebObstruction.forced
end ChebObstruction

