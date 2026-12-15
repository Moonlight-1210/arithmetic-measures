import LocalDefect

/-! Making any normalized orbit meeting [0,1] exceptional with
arbitrarily large prescribed margin, by a real polynomial field. -/
noncomputable section
open Real TraceRoots TraceNormalize ChebUnit SweepLimit SweepBase SweepHeight
open Polynomial MeasureTheory Filter ChebStability
open scoped Classical Topology
namespace LocalBump

def bump (a A : ℝ) (n : ℕ) (z : ℂ) := -(A:ℂ) * (1 - (z - (a:ℂ))^2)^n

lemma smooth (a A : ℝ) (n : ℕ) : Differentiable ℂ (bump a A n) := by
  unfold bump
  fun_prop

lemma real_eq (a A x : ℝ) (n : ℕ) :
    field (bump a A n) x = -A * (1 - (x-a)^2)^n := by
  have h : bump a A n (x:ℂ) = ((-A * (1 - (x-a)^2)^n : ℝ) : ℂ) := by
    simp [bump]
  rw [field,h,Complex.ofReal_re]

variable {p : P} {a A : ℝ}

lemma base_nn (ha : a ∈ I) {x : ℝ} (hx : x ∈ I) : 0 ≤ 1 - (x-a)^2 := by
  nlinarith [mul_nonneg (show 0 ≤ 1 - (x-a) by linarith [hx.2,ha.1])
    (show 0 ≤ 1 + (x-a) by linarith [hx.1,ha.2])]

lemma threshold {F : ℂ → ℂ} (hF : Differentiable ℂ F) (hp : Factor p) {c : ℝ}
    (h : ∀ x ∈ I, ‖aeval (x:ℂ) p‖ ≤ exp ((field F x - c)*p.natDegree)) :
    c ≤ value F := by
  obtain ⟨x,hx,hu⟩ := (ChebMain.level_iff I (field F) (value F)).mp
    (ChebUnit.minimum hF).1.1 p hp.irred.ne_zero
  rw [ChebWeighted.normAt] at hu
  have he := hu.trans (mul_le_mul_of_nonneg_left (h x hx) (exp_pos _).le)
  rw [← exp_add, exp_le_exp] at he
  apply le_of_mul_le_mul_right _ (ChebOrbit.pos hp)
  linarith

lemma lower (hp : Factor p) (ha : a ∈ I) (hz : aeval (a:ℂ) p = 0) :
    ∃ M : ℝ, ∀ A : ℝ, 0 < A → ∃ n : ℕ, -M ≤ value (bump a A n) := by
  have hc : Continuous (fun x : ℝ => ‖aeval (x:ℂ) p‖) :=
    (p.continuous_aeval.comp Complex.continuous_ofReal).norm
  obtain ⟨y,_,hy⟩ := isCompact_Icc.exists_isMaxOn ⟨a,ha⟩ hc.continuousOn
  let B := ‖aeval (y:ℂ) p‖
  have hb : 0 ≤ B := norm_nonneg _
  refine ⟨B+1,?_⟩
  intro A hA
  have hd := ChebOrbit.pos hp
  obtain ⟨δ,hδ,ht⟩ := Metric.continuousAt_iff.mp (hc.continuousAt (x:=a))
    (exp (-A*p.natDegree)) (exp_pos _)
  let t := 1 - (min δ 1)^2
  have ht₀ : 0 ≤ t := by
    unfold t
    nlinarith [show (0:ℝ) < min δ 1 by positivity, min_le_right δ 1]
  have ht₁ : t < 1 := sub_lt_self _ (by positivity)
  have hu := (tendsto_pow_atTop_nhds_zero_of_lt_one ht₀ ht₁).const_mul A
  rw [mul_zero] at hu
  obtain ⟨n,hn⟩ := (hu.eventually (gt_mem_nhds one_pos)).exists
  refine ⟨n,threshold (smooth a A n) hp ?_⟩
  intro x hx
  rw [real_eq]
  by_cases h : dist x a < δ
  · have hs := ht h
    rw [hz, norm_zero, dist_zero_right, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at hs
    refine hs.le.trans (exp_le_exp.mpr (mul_le_mul_of_nonneg_right ?_ hd.le))
    have hl : (1-(x-a)^2)^n ≤ 1 := pow_le_one₀ (base_nn ha hx) (sub_le_self _ (sq_nonneg _))
    nlinarith
  have hdist : min δ 1 ≤ |x-a| := (min_le_left δ 1).trans (by simpa [Real.dist_eq] using le_of_not_gt h)
  have hs : 1 - (x-a)^2 ≤ t := by
    unfold t
    have he := pow_le_pow_left₀ (show (0:ℝ) ≤ min δ 1 by positivity) hdist 2
    rw [sq_abs] at he
    linarith
  have hv := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (base_nn ha hx) hs n) hA.le
  have hd' : (1:ℝ) ≤ p.natDegree := by exact_mod_cast Nat.succ_le_of_lt hp.degree
  have hm : B ≤ -A * (1 - (x-a)^2)^n - -(B+1) := by linarith
  refine (show ‖aeval (x:ℂ) p‖ ≤ B from hy hx).trans ?_
  refine (hm.trans (le_mul_of_one_le_right (hb.trans hm) hd')).trans ?_
  exact (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)

lemma upper (hp : Factor p) (ha : a ∈ I) (hz : aeval (a:ℂ) p = 0)
    (hA : 0 < A) (n : ℕ) :
    score (bump a A n) p ≤ -A / p.natDegree + H p := by
  have hi (z : ℂ) (_ : z ∈ rootsOf p) :=
    SweepMix.cont_int (SweepDisk.support z) (continuous_field (smooth a A n))
  have hn (z : ℂ) (h : z ∈ rootsOf p) : (∫ x, field (bump a A n) x ∂SweepDisk.β z) ≤ 0 := by
    have hi' : (fun x => field (bump a A n) x) ≤ᵐ[SweepDisk.β z] fun _ => (0:ℝ) := by
      filter_upwards [Measure.support_mem_ae] with x hx
      rw [real_eq]
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hA.le)
        (pow_nonneg (base_nn ha (SweepDisk.support z hx)) _)
    simpa using integral_mono_ae (hi z h) (integrable_const _) hi'
  have hr : (a:ℂ) ∈ rootsOf p :=
    Multiset.mem_toFinset.mpr (mem_aroots.mpr ⟨hp.irred.ne_zero,hz⟩)
  rw [score, objective, SweepMix.integral hp hi]
  apply add_le_add_left
  apply div_le_div_of_nonneg_right _ (ChebOrbit.pos hp).le
  rw [← Finset.add_sum_erase _ _ hr, SweepMetric.beta_eq ha, integral_dirac, real_eq,
    sub_self, zero_pow (by decide : 2 ≠ 0), sub_zero, one_pow, mul_one]
  exact add_le_of_nonpos_right (Finset.sum_nonpos fun z h => hn z (Finset.mem_of_mem_erase h))

theorem force_bump (hp : Factor p) (ha : a ∈ I) (hz : aeval (a:ℂ) p = 0) (T : ℝ) :
    ∃ (A : ℝ) (n : ℕ), 0 < A ∧ T < SweepExceptional.deficit (bump a A n) p := by
  obtain ⟨M,hM⟩ := lower hp ha hz
  let A := max 1 ((T + M + H p) * p.natDegree + 1)
  have hA : 0 < A := lt_max_of_lt_left one_pos
  obtain ⟨n,hn⟩ := hM A hA
  refine ⟨A,n,hA,?_⟩
  have ht : -A / p.natDegree < -(T + M + H p) := by
    rw [div_lt_iff₀ (ChebOrbit.pos hp)]
    unfold A
    linarith [le_max_right 1 ((T+M+H p)*p.natDegree+1)]
  unfold SweepExceptional.deficit
  linarith [upper hp ha hz hA n]

theorem force (hp : Factor p) (ha : a ∈ I) (hz : aeval (a:ℂ) p = 0) (T : ℝ) :
    ∃ F : ℂ → ℂ, Differentiable ℂ F ∧ T < SweepExceptional.deficit F p := by
  obtain ⟨A,n,_,h⟩ := force_bump hp ha hz T
  exact ⟨bump a A n,smooth a A n,h⟩

theorem low (hp : Factor p) (ha : a ∈ I) (hz : aeval (a:ℂ) p = 0) :
    ∃ F : ℂ → ℂ, Differentiable ℂ F ∧ SweepExceptional.Low F p := by
  obtain ⟨F,hF,h⟩ := force hp ha hz 0
  exact ⟨F,hF,hp,h⟩

#print axioms lower
#print axioms upper
#print axioms force_bump
#print axioms force
#print axioms low
end LocalBump
