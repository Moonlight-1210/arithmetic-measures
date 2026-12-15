import SweepLimit
import ChebActiveLimit
import RadialRepair

/-!
A fixed active polynomial controls an actual integer resultant, with
the degree of the moving polynomial as denominator. Both the exact
and the radially regularized sweeps retain the extra defect term.
-/
noncomputable section
open Real MeasureTheory Filter Polynomial TraceRoots TraceNormalize ChebUnit
open SweepBase SweepHeight SweepTests ChebExceptional
open scoped Classical Topology
namespace SweepFixed

variable {R p : P} {r : ℝ}

lemma evaluation (hR : Factor R) (hp : Factor p) (hne : R ≠ p) :
    log |((Polynomial.resultant R p R.natDegree p.natDegree : ℤ):ℝ)| =
      p.natDegree * logLead R + ∑ z ∈ rootsOf R, log ‖aeval z p‖ := by
  have he (z : ℂ) (hz : z ∈ rootsOf R) :=
    log_eval hp.irred.ne_zero hp.simple z (Finset.disjoint_left.mp (hR.disjoint hp hne) hz)
  rw [(ChebPair.resultant_log hR hp hne).2,
    Finset.sum_congr rfl (fun z hz => (he z hz).2),Finset.sum_add_distrib,
    Finset.sum_const,nsmul_eq_mul,count_roots hR.simple,add_assoc]

lemma sum_bound (hR : Factor R) (hp : Factor p) (hne : R ≠ p)
    {ν : ℂ → Measure ℝ} {t : ℝ}
    (h : ∀ z ∈ rootsOf R,
      Integrable (fun x : ℝ => log ‖aeval (x:ℂ) p‖) (ν z) ∧
      log ‖aeval z p‖ - p.natDegree * G z + defect z * total p / 8 + t*p.natDegree ≤
        ∫ x : ℝ, log ‖aeval (x:ℂ) p‖ ∂ν z) :
    log |((Polynomial.resultant R p R.natDegree p.natDegree : ℤ):ℝ)| / R.natDegree +
      loss R * total p / 8 ≤ slack (SweepMix.mix R ν) (H R - t) p := by
  have hi := fun z hz => (h z hz).1
  have ht := Finset.sum_le_sum fun z hz => (h z hz).2
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_sub_distrib,
    Finset.sum_const,nsmul_eq_mul,count_roots hR.simple,← Finset.mul_sum,← Finset.sum_div,
    ← Finset.sum_mul] at ht
  rw [evaluation hR hp hne,slack,SweepMix.integral hR hi,H,loss]
  have hd := ChebOrbit.pos hR
  field_simp
  linarith

theorem finite (hR : Factor R) (hp : Factor p) (hne : R ≠ p) :
    log |((Polynomial.resultant R p R.natDegree p.natDegree : ℤ):ℝ)| / R.natDegree +
      loss R * total p / 8 ≤ slack (law R hR : Measure ℝ) (H R) p := by
  rw [law,ProbabilityMeasure.coe_mk,← sub_zero (H R)]
  apply sum_bound hR hp hne
  intro z hz
  have hn := (log_eval hp.irred.ne_zero hp.simple z
    (Finset.disjoint_left.mp (hR.disjoint hp hne) hz)).1
  simpa only [zero_mul,add_zero] using (SweepTests.point hp.irred.ne_zero hn).2

lemma radial_point (hp : Factor p) {z : ℂ} (hz : z ∉ rootsOf p)
    (hr : 0 < r) (hr1 : r < 1) :
    Integrable (fun x : ℝ => log ‖aeval (x:ℂ) p‖) (RadialBase.ν r z) ∧
      log ‖aeval z p‖ - p.natDegree * G z + defect z * total p / 8 + log r*p.natDegree ≤
        ∫ x : ℝ, log ‖aeval (x:ℂ) p‖ ∂RadialBase.ν r z := by
  have ha : ∀ᵐ x : ℝ ∂RadialBase.ν r z, (x:ℂ) ∉ rootsOf p := by
    have hh : ∀ᵐ x : ℝ ∂RadialBase.ν r z, ∀ w ∈ rootsOf p, (x:ℂ) ≠ w :=
      (ae_ball_iff (rootsOf p).countable_toSet).mpr fun w _ => (RadialBase.exact hr hr1 z w).1
    exact hh.mono fun x hx hmem => hx x hmem rfl
  have he : (fun x : ℝ => log ‖aeval (x:ℂ) p‖) =ᵐ[RadialBase.ν r z]
      (fun x => logLead p + ∑ w ∈ rootsOf p, log ‖(x:ℂ)-w‖) :=
    ha.mono fun x hx => (log_eval hp.irred.ne_zero hp.simple x hx).2
  have hi (w : ℂ) (_ : w ∈ rootsOf p) := (RadialBase.exact hr hr1 z w).2.1
  have hj := integrable_finsetSum (rootsOf p) hi
  have ht (w : ℂ) (hw : w ∈ rootsOf p) :
      log ‖z-w‖ - G z + defect z*defect w/8 + log r ≤
        ∫ x : ℝ, log ‖(x:ℂ)-w‖ ∂RadialBase.ν r z := by
    have hh := RadialKernel.bound hr hr1 z w
    rw [if_neg (show z ≠ w from fun e => hz (e.symm ▸ hw))] at hh
    rw [(RadialBase.exact hr hr1 z w).2.2]
    linarith
  have hl := Finset.sum_le_sum ht
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_sub_distrib,
    Finset.sum_const,Finset.sum_const,nsmul_eq_mul,nsmul_eq_mul,count_roots hp.simple,
    ← Finset.sum_div,← Finset.mul_sum,sum_roots hp.simple defect] at hl
  refine ⟨((integrable_const _).add hj).congr he.symm,?_⟩
  rw [(log_eval hp.irred.ne_zero hp.simple z hz).2,integral_congr_ae he,
    integral_add (integrable_const _) hj,integral_const,probReal_univ,one_smul,
    integral_finsetSum _ hi,total]
  linarith

theorem radial (hR : Factor R) (hp : Factor p) (hne : R ≠ p) (hr : 0 < r) (hr1 : r < 1) :
    log |((Polynomial.resultant R p R.natDegree p.natDegree : ℤ):ℝ)| / R.natDegree +
      loss R * total p / 8 ≤ slack (SweepMix.mix R (RadialBase.ν r)) (H R - log r) p :=
  sum_bound hR hp hne fun _ hz =>
    radial_point hp (Finset.disjoint_left.mp (hR.disjoint hp hne) hz) hr hr1

theorem repaired (hR : Factor R) (hp : Factor p) (hne : R ≠ p) (hr : 0 < r) (hr1 : r < 1) :
    log |((Polynomial.resultant R p R.natDegree p.natDegree : ℤ):ℝ)| / R.natDegree ≤
      slack (SweepMix.mix R (RadialBase.ν r)) (H R + RadialRepair.cost r R) p := by
  have hh := radial hR hp hne hr hr1
  have hc : 0 ≤ (log 4 - 2*log (1-r)) / R.natDegree := by
    apply div_nonneg _ (Nat.cast_nonneg _)
    linarith [log_nonneg (show (1:ℝ) ≤ 4 by norm_num),
      log_nonpos (sub_nonneg.mpr hr1.le) (sub_le_self 1 hr.le)]
  unfold slack at hh ⊢
  unfold RadialRepair.cost
  linarith [mul_nonneg hc (Nat.cast_nonneg (α:=ℝ) p.natDegree),
    mul_nonneg (loss_nonneg R) (total_nonneg p)]

variable {F : ℂ → ℂ} {μ : ProbabilityMeasure ℝ} {J : ℝ} {S : ℕ → P}

theorem limit (hF : Differentiable ℂ F) (hμ : Attains F (μ : Measure ℝ) J) (hp : Factor p)
    (ha : (∫ x : ℝ, log ‖aeval (x:ℂ) p‖ ∂(μ : Measure ℝ)) = -J * p.natDegree)
    (hs : ∀ n, Factor (S n)) (hinj : Function.Injective S)
    (ht : Tendsto (fun n => SweepLimit.score F (S n)) atTop (𝓝 (value F))) :
    (∀ᶠ n in atTop, Polynomial.resultant (S n) p (S n).natDegree p.natDegree ≠ 0) ∧
    Tendsto (fun n => log |((Polynomial.resultant (S n) p (S n).natDegree p.natDegree :
      ℤ):ℝ)| / (S n).natDegree) atTop (𝓝 0) := by
  have hne : ∀ᶠ n in atTop, S n ≠ p :=
    (ChebEmpirical.eventually_not_dvd hs hinj hp.irred.ne_zero).mono
      fun _ hn h => hn (dvd_of_eq h)
  have hn := hne.mono fun n h => (ChebPair.resultant_log (hs n) hp h).1
  obtain ⟨hσ,hH,_⟩ := ChebUnit.convergence hF hμ (rows hs hinj) ht
  have hz := ChebActiveLimit.zero_of_active hμ.1 (rows hs hinj) hσ hH hp.irred.ne_zero ha
  refine ⟨hn,tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hz ?_ ?_⟩
  · filter_upwards [hn] with n hh
    apply div_nonneg (log_nonneg _) (Nat.cast_nonneg _)
    exact_mod_cast Int.one_le_abs hh
  filter_upwards [hne] with n hh
  exact (le_add_of_nonneg_right (div_nonneg
    (mul_nonneg (loss_nonneg _) (total_nonneg _)) (by norm_num))).trans (finite (hs n) hp hh)

theorem low (hF : Differentiable ℂ F) (hp : Low F p) (hs : ∀ n, Factor (S n))
    (hinj : Function.Injective S)
    (ht : Tendsto (fun n => SweepLimit.score F (S n)) atTop (𝓝 (value F))) :
    (∀ᶠ n in atTop, Polynomial.resultant (S n) p (S n).natDegree p.natDegree ≠ 0) ∧
    Tendsto (fun n => log |((Polynomial.resultant (S n) p (S n).natDegree p.natDegree :
      ℤ):ℝ)| / (S n).natDegree) atTop (𝓝 0) := by
  obtain ⟨μ,J,hμ⟩ := attaining_probability hF
  exact limit hF hμ hp.factor (active hF hp hμ) hs hinj ht

#print axioms SweepFixed.finite
#print axioms radial
#print axioms repaired
#print axioms SweepFixed.limit
#print axioms low
end SweepFixed
