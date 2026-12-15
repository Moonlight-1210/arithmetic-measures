import RadialObjective

/-!
Only the test by the original irreducible polynomial incurs a diagonal
loss. Its own discriminant, leading coefficient and disk defects already
pay part of that loss. The remaining positive part suffices for all tests.
-/

noncomputable section
open MeasureTheory Real TraceRoots TraceNormalize Polynomial ChebUnit
  SweepBase SweepHeight RadialBase
open RadialObjective (row)
open RadialEnergy (L)
open ChebExceptional (slack)
open scoped Classical

namespace RadialRefund

def rebate (R : P) :=
  (log |(R.discr:ℝ)| + 2*logLead R) / (R.natDegree:ℝ)^2 + loss R^2 / 8

def cost (r : ℝ) (R : P) :=
  max 0 (L r / R.natDegree - rebate R) - log r

variable {R p : P} {r : ℝ}

lemma point (hR : Factor R) (hr : 0 < r) (hr1 : r < 1) {z : ℂ} (hz : z ∈ rootsOf R) :
    Integrable (fun x : ℝ => log ‖aeval (x:ℂ) R‖) (ν r z) ∧
    logLead R + (∑ w ∈ rootsOf R, log ‖z-w‖) - R.natDegree * G z +
      defect z * (∑ w ∈ rootsOf R, defect w) / 8 + R.natDegree * log r - L r ≤
      ∫ x : ℝ, log ‖aeval (x:ℂ) R‖ ∂ν r z := by
  have ha : ∀ᵐ x : ℝ ∂ν r z, (x:ℂ) ∉ rootsOf R := by
    have hh : ∀ᵐ x : ℝ ∂ν r z, ∀ w ∈ rootsOf R, (x:ℂ) ≠ w :=
      (ae_ball_iff (rootsOf R).countable_toSet).mpr fun w _ => (RadialBase.exact hr hr1 z w).1
    exact hh.mono fun x hx hmem => hx x hmem rfl
  have he : (fun x : ℝ => log ‖aeval (x:ℂ) R‖) =ᵐ[ν r z]
      (fun x => logLead R + ∑ w ∈ rootsOf R, log ‖(x:ℂ)-w‖) :=
    ha.mono fun x hx => (log_eval hR.irred.ne_zero hR.simple x hx).2
  have hi (w : ℂ) (_ : w ∈ rootsOf R) := (RadialBase.exact hr hr1 z w).2.1
  have hj := integrable_finsetSum (rootsOf R) hi
  have ht (w : ℂ) (_ : w ∈ rootsOf R) :
      log ‖z-w‖ - G z + defect z*defect w/8 + log r - (if z = w then L r else 0) ≤
        ∫ x : ℝ, log ‖(x:ℂ)-w‖ ∂ν r z := by
    rw [(RadialBase.exact hr hr1 z w).2.2,L]
    linarith [RadialKernel.bound hr hr1 z w]
  have hl := Finset.sum_le_sum ht
  rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib,
    Finset.sum_sub_distrib,Finset.sum_const,Finset.sum_const,nsmul_eq_mul,nsmul_eq_mul,
    count_roots hR.simple,← Finset.sum_div,← Finset.mul_sum,Finset.sum_ite_eq,if_pos hz] at hl
  refine ⟨((integrable_const _).add hj).congr he.symm,?_⟩
  rw [integral_congr_ae he,integral_add (integrable_const _) hj,
    integral_const,probReal_univ,one_smul,integral_finsetSum _ hi]
  linarith

theorem self_raw (hR : Factor R) (hr : 0 < r) (hr1 : r < 1) :
    R.natDegree * rebate R - L r ≤ slack (row r R) (H R - log r) R := by
  have hi := fun z hz => (point hR hr hr1 (z:=z) hz).1
  have hl := Finset.sum_le_sum fun z hz => (point hR hr hr1 (z:=z) hz).2
  rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib,
    Finset.sum_sub_distrib,Finset.sum_add_distrib,
    Finset.sum_const,Finset.sum_const,Finset.sum_const,
    nsmul_eq_mul,nsmul_eq_mul,nsmul_eq_mul,count_roots hR.simple,
    ← Finset.mul_sum,← Finset.sum_div,← Finset.sum_mul] at hl
  rw [rebate,slack,row,SweepMix.integral hR hi,ChebOrbit.log_discr hR,H,loss]
  have hd := ChebOrbit.pos hR
  field_simp
  linarith

theorem self (hR : Factor R) (hr : 0 < r) (hr1 : r < 1) :
    R.natDegree * max 0 (rebate R - L r / R.natDegree) ≤
      slack (row r R) (H R + cost r R) R := by
  have h := self_raw hR hr hr1
  have hd := ChebOrbit.pos hR
  have he := mul_div_cancel₀ (L r) hd.ne'
  unfold slack at h ⊢
  unfold cost
  rcases le_total (rebate R) (L r / R.natDegree) with h₁ | h₁
  · rw [max_eq_left (sub_nonpos.mpr h₁),max_eq_right (sub_nonneg.mpr h₁)]
    linarith
  rw [max_eq_right (sub_nonneg.mpr h₁),max_eq_left (sub_nonpos.mpr h₁)]
  linarith

theorem other (hR : Factor R) (hp : Factor p) (hne : R ≠ p) (hr : 0 < r) (hr1 : r < 1) :
    RadialObjective.res R p + loss R * SweepTests.total p / 8 +
      max 0 (L r / R.natDegree - rebate R) * p.natDegree ≤
      slack (row r R) (H R + cost r R) p := by
  have h := SweepFixed.radial hR hp hne hr hr1
  unfold slack at h ⊢
  unfold cost row RadialObjective.res
  linarith

theorem feasible (hR : Factor R) (hr : 0 < r) (hr1 : r < 1) :
    Feasible (row r R) (H R + cost r R) := by
  have hf := RadialRepair.feasible hR hr hr1
  have hi : IsProbabilityMeasure (row r R) := hf.2.1
  refine ⟨hf.1,RadialRepair.all_tests ?_⟩
  intro p hp
  refine ⟨hf.2.2.2 p hp.irred.ne_zero,(hf.2.2.1 p hp.irred.ne_zero).1,?_⟩
  have hn : 0 ≤ slack (row r R) (H R + cost r R) p := by
    by_cases he : R = p
    · subst p
      exact (mul_nonneg (Nat.cast_nonneg _) (le_max_left _ _)).trans (self hR hr hr1)
    have hu : 0 ≤ RadialObjective.res R p := by
      apply div_nonneg (log_nonneg _) (Nat.cast_nonneg _)
      exact_mod_cast Int.one_le_abs (ChebPair.resultant_log hR hp he).1
    exact (add_nonneg (add_nonneg hu (div_nonneg (mul_nonneg
      (loss_nonneg R) (SweepTests.total_nonneg p)) (by norm_num)))
      (mul_nonneg (le_max_left _ _) (Nat.cast_nonneg _))).trans (other hR hp he hr hr1)
  unfold slack at hn
  linarith

lemma rebate_nonneg (hR : Factor R) : 0 ≤ rebate R := by
  have hd : 0 ≤ log |(R.discr:ℝ)| := log_nonneg (by
    exact_mod_cast Int.one_le_abs (ChebOrbit.discr_ne hR))
  have ha := TraceArcsine.lead_nonneg hR.irred.ne_zero
  unfold rebate
  positivity

lemma cost_le (hR : Factor R) (hr : 0 < r) (hr1 : r < 1) :
    cost r R ≤ RadialRepair.cost r R := by
  have hn : 0 ≤ L r := by
    unfold L
    linarith [log_nonneg (show (1:ℝ) ≤ 4 by norm_num),
      log_nonpos (sub_nonneg.mpr hr1.le) (sub_le_self 1 hr.le)]
  exact sub_le_sub (max_le (div_nonneg hn (Nat.cast_nonneg R.natDegree))
    (sub_le_self _ (rebate_nonneg hR))) le_rfl

theorem gain (hR : Factor R) (hr : 0 < r) (hr1 : r < 1) :
    |rebate R - L r / R.natDegree| + (L r - L (r^2)) / R.natDegree ≤
      TraceEmbedding.energy (row r R) + 2*(H R + cost r R) := by
  have hu := RadialEnergy.gain_exact hR hr hr1
  have he : rebate R + (2*L r - L (r^2)) / R.natDegree ≤
      TraceEmbedding.energy (row r R) + 2*(H R + (L r / R.natDegree - log r)) := by
    rw [rebate,add_div]
    unfold row
    unfold RadialRepair.cost at hu
    unfold L at *
    linarith
  rw [sub_div,mul_div_assoc (2:ℝ) (L r)] at he
  rw [sub_div (L r),cost]
  rcases le_total (rebate R) (L r / R.natDegree) with h|h
  · rw [abs_of_nonpos (sub_nonpos.mpr h),max_eq_right (sub_nonneg.mpr h)]
    linarith
  rw [abs_of_nonneg (sub_nonneg.mpr h),max_eq_left (sub_nonpos.mpr h)]
  linarith

#print axioms self_raw
#print axioms self
#print axioms other
#print axioms feasible
#print axioms cost_le
#print axioms gain
end RadialRefund
