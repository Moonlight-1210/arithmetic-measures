import ChebBernstein

/-!
A holomorphic majorant Q of the boundary weight permits a weighted
Bernstein–Walsh estimate by the maximum modulus principle.
-/
noncomputable section
open Real Polynomial TraceRoots Metric ChebBernstein
open scoped Classical
namespace ChebTilt

variable {u : ℂ} {b t x : ℝ} {f : ℝ → ℝ} {Q : ℂ → ℂ}

lemma radial (hu : u ≠ 0) (hu1 : ‖u‖ ≤ 1) (ht : 0 ≤ t) (ht1 : t ≤ 1)
    (hx : x ∈ Set.Icc (0:ℝ) 1) (hz : ‖J u - (x:ℂ)‖ ≤ t^2) :
    1 - ‖u‖ ≤ 2*t ∧ ‖u‖⁻¹ - ‖u‖ ≤ 8*t := by
  have hu0 := norm_pos_iff.mpr hu
  have he := (ellipse hu).ge.trans (focal_bound hx hz)
  have hl := log_bound hu0 hu1 ht he
  rw [log_inv] at hl
  have hr : 1 - ‖u‖ ≤ 2*t := by linarith [log_le_sub_one_of_pos hu0]
  exact ⟨hr, by linarith [show t^2 ≤ t by nlinarith]⟩

private lemma tilted_norm (p : TraceRoots.P) (Q : ℂ → ℂ) (v : ℂ) :
    ‖pullback p v * Complex.exp (-(p.natDegree:ℂ) * Q v)‖ =
      ‖pullback p v‖ * exp (-(p.natDegree:ℝ) * (Q v).re) := by
  rw [norm_mul, Complex.norm_exp]
  simp

/-- After cancelling the holomorphic majorant the pullback is uniformly
bounded on the entire closed disk, including its centre. -/
theorem disk_weighted (p : TraceRoots.P)
    (h : ∀ y ∈ Set.Icc (0:ℝ) 1, ‖aeval (y:ℂ) p‖ ≤ exp ((f y - b)*p.natDegree))
    (hq : Differentiable ℂ Q)
    (hboundary : ∀ v : ℂ, ‖v‖ = 1 → ∀ y ∈ Set.Icc (0:ℝ) 1,
      J v = (y:ℂ) → f y ≤ (Q v).re)
    (hu1 : ‖u‖ ≤ 1) :
    ‖pullback p u‖ ≤ exp (((Q u).re - b)*p.natDegree) := by
  let g (v : ℂ) := pullback p v * Complex.exp (-(p.natDegree:ℂ) * Q v)
  have hg : Differentiable ℂ g := (entire p).mul (by fun_prop)
  have hb : ‖g u‖ ≤ exp (-b*p.natDegree) := by
    refine Complex.norm_le_of_forall_mem_frontier_norm_le
      (U := closedBall (0:ℂ) 1) isBounded_closedBall hg.diffContOnCl ?_ ?_
    · intro v hv
      rw [frontier_closedBall _ one_ne_zero, mem_sphere, dist_zero_right] at hv
      obtain ⟨y, hy, he⟩ := boundary hv
      have hv0 : v ≠ 0 := norm_ne_zero_iff.mp (by rw [hv]; norm_num)
      unfold g
      rw [tilted_norm, pullback_eq p hv0, he, norm_mul, norm_pow, hv, one_pow, one_mul]
      apply (mul_le_mul_of_nonneg_right (h y hy) (exp_pos _).le).trans
      rw [← exp_add]
      apply exp_le_exp.mpr
      linarith [mul_le_mul_of_nonneg_right (hboundary v hv y hy he)
        (Nat.cast_nonneg (α:=ℝ) p.natDegree)]
    rw [isClosed_closedBall.closure_eq, mem_closedBall, dist_zero_right]
    exact hu1
  unfold g at hb
  rw [tilted_norm] at hb
  apply le_of_mul_le_mul_right _ (exp_pos (-(p.natDegree:ℝ) * (Q u).re))
  rw [← exp_add, show ((Q u).re - b) * p.natDegree +
    -(p.natDegree:ℝ) * (Q u).re = -b * p.natDegree by ring]
  exact hb

/-- The majorant pays its interior real part plus the geometric cost 2t. -/
theorem weighted (p : TraceRoots.P)
    (h : ∀ y ∈ Set.Icc (0:ℝ) 1, ‖aeval (y:ℂ) p‖ ≤ exp ((f y - b)*p.natDegree))
    (hq : Differentiable ℂ Q)
    (hboundary : ∀ v : ℂ, ‖v‖ = 1 → ∀ y ∈ Set.Icc (0:ℝ) 1,
      J v = (y:ℂ) → f y ≤ (Q v).re)
    (hu : u ≠ 0) (hu1 : ‖u‖ ≤ 1) (ht : 0 ≤ t)
    (hx : x ∈ Set.Icc (0:ℝ) 1) (hz : ‖J u - (x:ℂ)‖ ≤ t^2) :
    ‖aeval (J u) p‖ ≤ exp (((Q u).re - b + 2*t)*p.natDegree) := by
  have hu0 := norm_pos_iff.mpr hu
  have hl := log_bound hu0 hu1 ht ((ellipse hu).ge.trans (focal_bound hx hz))
  have hp := disk_weighted p h hq hboundary hu1
  rw [pullback_eq p hu, norm_mul, norm_pow] at hp
  calc
    _ ≤ (‖u‖⁻¹)^p.natDegree * exp (((Q u).re - b)*p.natDegree) := by
      rw [inv_pow, ← div_eq_inv_mul, le_div_iff₀ (pow_pos hu0 _), mul_comm]
      exact hp
    _ = exp (p.natDegree * log (‖u‖⁻¹) + ((Q u).re - b)*p.natDegree) := by
      rw [exp_add, exp_nat_mul, exp_log (inv_pos.mpr hu0)]
    _ ≤ _ := exp_le_exp.mpr (by
      linarith [mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α:=ℝ) p.natDegree)])

#print axioms ChebTilt.radial
#print axioms ChebTilt.weighted
end ChebTilt

