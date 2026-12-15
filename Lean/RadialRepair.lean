import RadialExact
import RadialKernel
import SweepTests
import ChebBlock

/-!
Repair of one finite orbit by radial regularization of every swept
probability. The diagonal loss is paid at most once per test root.
The argument first treats irreducible factors, and then uses the
mass-preserving integer decomposition to handle arbitrary multiplicities
and content.
-/

noncomputable section
open MeasureTheory Real TraceRoots TraceNormalize ChebUnit SweepBase SweepHeight
  RadialBase Polynomial
open scoped Classical
namespace RadialRepair

def cost (r : ℝ) (R : P) := (log 4 - 2*log (1-r)) / R.natDegree - log r

variable {r : ℝ} {R p : P}

def Test (μ : Measure ℝ) (A : ℝ) (p : P) : Prop :=
  (∀ᵐ x : ℝ ∂μ, aeval (x:ℂ) p ≠ 0) ∧
  Integrable (fun x : ℝ => log ‖aeval (x:ℂ) p‖) μ ∧
  -A * p.natDegree ≤ ∫ x : ℝ, log ‖aeval (x:ℂ) p‖ ∂μ

theorem all_tests {μ : Measure ℝ} [IsProbabilityMeasure μ] {A : ℝ}
    (h : ∀ p : P, Factor p → Test μ A p) : ChebEnergy.Tests μ A := by
  have extend (p : P) (hp : p ≠ 0) : Test μ A p := by
    obtain ⟨D,c,hm,hc,hD⟩ := ChebBlock.decompose hp (show (0:ℝ) < 1 from zero_lt_one)
    rw [one_mul] at hm
    have hr : ∀ᵐ x : ℝ ∂μ, TraceMajorant.regular D.s x :=
      (ae_ball_iff D.s.countable_toSet).mpr fun q hq => (h q (D.factor q hq)).1
    have he : (fun x : ℝ => log ‖aeval (x:ℂ) p‖) =ᵐ[μ]
        (fun x : ℝ => D.value x + c) := by
      filter_upwards [hr] with x hx
      simpa only [one_mul] using ((hD x).2 hx).symm
    have hi (q : P) (hq : q ∈ D.s) :
        Integrable (fun x : ℝ => D.w q * log ‖aeval (x:ℂ) q‖) μ :=
      (h q (D.factor q hq)).2.1.const_mul _
    have hj : Integrable (fun x : ℝ => D.value x) μ := integrable_finsetSum _ hi
    refine ⟨hr.mono fun x hx => (hD x).1.mp hx,
      (hj.add (integrable_const c)).congr he.symm,?_⟩
    rw [integral_congr_ae he,integral_add hj (integrable_const c),integral_const,
      probReal_univ,one_smul,← hm,TraceBridge.mass,Finset.mul_sum]
    refine le_trans ?_ (le_add_of_nonneg_right hc)
    unfold Block.value
    rw [integral_finsetSum _ hi]
    apply Finset.sum_le_sum
    intro q hq
    rw [integral_const_mul,mul_left_comm]
    exact mul_le_mul_of_nonneg_left (h q (D.factor q hq)).2.2 (D.nonneg q)
  exact ⟨inferInstance,fun p hp => (extend p hp).2,fun p hp => (extend p hp).1⟩

lemma raw (hR : Factor R) (hp : Factor p) :
    0 ≤ (∑ w ∈ rootsOf p, ∑ z ∈ rootsOf R, log ‖z-w‖) +
      logLead R * p.natDegree + logLead p * R.natDegree := by
  have h : TracePoisson.integralBlock (rootsOf R) (rootsOf p) (logLead R) (logLead p) := by
    by_cases he : R = p
    · subst p
      exact TraceRoots.diagonal R hR.irred.ne_zero hR.simple
    exact TraceRoots.cross R p hR.irred.ne_zero hp.irred.ne_zero hR.simple hp.simple
      (hR.disjoint hp he)
  unfold TracePoisson.integralBlock at h
  rwa [count_roots hR.simple,count_roots hp.simple,Finset.sum_comm] at h

lemma factor_test {μ : Measure ℝ} [IsProbabilityMeasure μ] (hR : Factor R) (hp : Factor p)
    (h : ∀ w : ℂ, (∀ᵐ x : ℝ ∂μ, (x:ℂ) ≠ w) ∧
      Integrable (fun x : ℝ => log ‖(x:ℂ)-w‖) μ ∧
      (∑ z ∈ rootsOf R, log ‖z-w‖) / R.natDegree - (H R + cost r R) +
        logLead R / R.natDegree ≤ ∫ x : ℝ, log ‖(x:ℂ)-w‖ ∂μ) :
    Test μ (H R + cost r R) p := by
  have hr : ∀ᵐ x : ℝ ∂μ, (x:ℂ) ∉ rootsOf p := by
    have ha : ∀ᵐ x : ℝ ∂μ, ∀ w ∈ rootsOf p, (x:ℂ) ≠ w :=
      (ae_ball_iff (rootsOf p).countable_toSet).mpr fun w _ => (h w).1
    exact ha.mono fun x hx hmem => hx x hmem rfl
  have he : (fun x : ℝ => log ‖aeval (x:ℂ) p‖) =ᵐ[μ]
      (fun x : ℝ => logLead p + ∑ w ∈ rootsOf p, log ‖(x:ℂ)-w‖) :=
    hr.mono fun x hx => (log_eval hp.irred.ne_zero hp.simple x hx).2
  have hi (w : ℂ) (_ : w ∈ rootsOf p) := (h w).2.1
  have hj := integrable_finsetSum (rootsOf p) hi
  refine ⟨hr.mono fun x hx => (log_eval hp.irred.ne_zero hp.simple x hx).1,
    ((integrable_const _).add hj).congr he.symm,?_⟩
  rw [integral_congr_ae he,integral_add (integrable_const _) hj,
    integral_const,probReal_univ,one_smul,integral_finsetSum _ hi]
  have hl := Finset.sum_le_sum (s:=rootsOf p) fun w _ => (h w).2.2
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_const,
    Finset.sum_const, nsmul_eq_mul,nsmul_eq_mul,count_roots hp.simple,← Finset.sum_div] at hl
  have hd := ChebOrbit.pos hR
  have ha := div_nonneg (raw hR hp) hd.le
  rw [add_div,add_div,mul_div_cancel_right₀ _ hd.ne',mul_comm (logLead R),
    mul_div_assoc] at ha
  linarith

lemma point (hr : 0 < r) (hr1 : r < 1) (z w : ℂ) :
    log ‖z-w‖ - G z + log r - (if z=w then log 4 - 2*log (1-r) else 0) ≤
      ∫ x : ℝ, log ‖(x:ℂ)-w‖ ∂ν r z := by
  rw [(RadialBase.exact hr hr1 z w).2.2]
  linarith [RadialKernel.bound hr hr1 z w, mul_nonneg (defect_nonneg z) (defect_nonneg w)]

theorem potential (hR : Factor R) (hr : 0 < r) (hr1 : r < 1) (w : ℂ) :
    (∀ᵐ x : ℝ ∂SweepMix.mix R (ν r), (x:ℂ) ≠ w) ∧
    Integrable (fun x : ℝ => log ‖(x:ℂ)-w‖) (SweepMix.mix R (ν r)) ∧
    (∑ z ∈ rootsOf R, log ‖z-w‖) / R.natDegree - (H R + cost r R) +
      logLead R / R.natDegree ≤ ∫ x : ℝ, log ‖(x:ℂ)-w‖ ∂SweepMix.mix R (ν r) := by
  have hi (z : ℂ) (_ : z ∈ rootsOf R) := (RadialBase.exact hr hr1 z w).2.1
  refine ⟨SweepMix.ae hR (fun z _ => (RadialBase.exact hr hr1 z w).1),
    SweepMix.integrable hR hi,?_⟩
  have hl := Finset.sum_le_sum (s:=rootsOf R) fun z _ => point hr hr1 z w
  rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_sub_distrib,
    Finset.sum_const,nsmul_eq_mul,count_roots hR.simple,Finset.sum_ite_eq'] at hl
  have hc : (if w ∈ rootsOf R then log 4 - 2*log (1-r) else 0) ≤
      log 4 - 2*log (1-r) := by
    split
    · exact le_rfl
    linarith [log_nonneg (show (1:ℝ) ≤ 4 by norm_num),
      log_nonpos (sub_nonneg.mpr hr1.le) (sub_le_self 1 hr.le)]
  rw [SweepMix.integral hR hi,H,cost]
  have hd := ChebOrbit.pos hR
  field_simp
  linarith

theorem feasible (hR : Factor R) (hr : 0 < r) (hr1 : r < 1) :
    Feasible (SweepMix.mix R (ν r)) (H R + cost r R) := by
  have := SweepMix.probability hR (RadialBase.probability r)
  exact ⟨SweepMix.support hR (RadialBase.support r),
    all_tests (fun _ hp => factor_test hR hp (potential hR hr hr1))⟩

#print axioms all_tests
#print axioms factor_test
#print axioms potential
#print axioms feasible
end RadialRepair
