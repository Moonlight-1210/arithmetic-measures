import SweepHeight
import SweepDisk

/-!
On the unit interval the Green function vanishes and balayage fixes
each point. For arbitrary finite conjugates the normalized Weil height
differs from the Green height by at most twice the mean radial defect.
The same defect controls the fraction outside each Green sublevel set.
-/
noncomputable section
open Real MeasureTheory Filter TraceRoots SweepBase SweepHeight
open scoped Classical Topology
namespace SweepMetric

variable {x : ℝ}

theorem norm_u (hx : x ∈ ChebUnit.I) : ‖u (x:ℂ)‖ = 1 := by
  have he := ChebBernstein.ellipse (u_ne (x:ℂ))
  rw [J_u, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hx.1,
    ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonpos (sub_nonpos.mpr hx.2)] at he
  have hn := norm_pos_iff.mpr (u_ne (x:ℂ))
  have hh := congrArg (fun r : ℝ => r * ‖u (x:ℂ)‖) he
  nlinarith [inv_mul_cancel₀ hn.ne']

theorem G_zero (hx : x ∈ ChebUnit.I) : G (x:ℂ) = 0 := by
  rw [G, norm_u hx, log_one, neg_zero]

theorem defect_zero (hx : x ∈ ChebUnit.I) : defect (x:ℂ) = 0 := by
  rw [defect, norm_u hx, one_pow, sub_self]

theorem beta_eq (hx : x ∈ ChebUnit.I) : SweepDisk.β (x:ℂ) = Measure.dirac x :=
  SweepDisk.boundary (norm_u hx)

/-- The usual absolute logarithmic Weil height on primitive irreducible
integer polynomials. The formula is used on simple conjugate sets. -/
def W (R : P) : ℝ :=
  (logLead R + ∑ z ∈ rootsOf R, log (max 1 ‖z‖)) / R.natDegree

private lemma log_six : log 6 ≤ 15/8 := by
  apply (log_le_iff_le_exp (by norm_num : (0:ℝ) < 6)).mpr
  refine le_trans ?_ (Real.sum_le_exp_of_nonneg (show (0:ℝ) ≤ 15/8 by norm_num) 5)
  norm_num [Finset.sum_range_succ, Nat.factorial]

lemma bounded (z : ℂ) : G z - log (max 1 ‖z‖) ≤ log 6 := by
  have he := ChebBernstein.ellipse (u_ne z)
  rw [J_u] at he
  have ht := norm_sub_le z 1
  rw [norm_one] at ht
  have hr : ‖u z‖⁻¹ ≤ 6 * max 1 ‖z‖ := by
    linarith [norm_nonneg (u z), le_max_left 1 ‖z‖, le_max_right 1 ‖z‖]
  have h := log_le_log (inv_pos.mpr (norm_pos_iff.mpr (u_ne z))) hr
  rw [log_inv, log_mul (by norm_num) (by positivity)] at h
  unfold G
  linarith

/-- A pointwise comparison uniform even for unbounded complex roots. -/
theorem gap (z : ℂ) :
    0 ≤ G z - log (max 1 ‖z‖) ∧ G z - log (max 1 ‖z‖) ≤ 2 * defect z := by
  refine ⟨sub_nonneg.mpr (max_log z), ?_⟩
  rcases le_total ‖u z‖ (1/4) with h | h
  · refine (bounded z).trans (log_six.trans ?_)
    unfold defect
    nlinarith [norm_nonneg (u z)]
  have hp := norm_pos_iff.mpr (u_ne z)
  have hh := self_le_sinh_iff.mpr (G_nonneg z)
  rw [G, sinh_eq, neg_neg, exp_neg, exp_log hp] at hh
  have hl : (‖u z‖⁻¹ - ‖u z‖) / 2 ≤ 2 * defect z := by
    apply le_of_mul_le_mul_right _ hp
    have ht := mul_le_mul_of_nonneg_right h (defect_nonneg z)
    unfold defect at *
    linarith [inv_mul_cancel₀ hp.ne']
  exact (sub_le_self _ (log_nonneg (le_max_left _ _))).trans (hh.trans hl)

theorem compare (R : P) : 0 ≤ H R - W R ∧ H R - W R ≤ 2 * loss R := by
  have hu := Finset.sum_le_sum (s:=rootsOf R) fun z _ => (gap z).2
  rw [← Finset.mul_sum] at hu
  rw [H, W, loss, ← sub_div, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib,
    ← mul_div_assoc]
  exact ⟨div_nonneg (Finset.sum_nonneg fun z _ => (gap z).1) (Nat.cast_nonneg _),
    div_le_div_of_nonneg_right hu (Nat.cast_nonneg _)⟩

theorem weil_limit {R : ℕ → P} {J : ℝ}
    (h : Tendsto (fun n => H (R n)) atTop (𝓝 J))
    (hd : Tendsto (fun n => loss (R n)) atTop (𝓝 0)) :
    Tendsto (fun n => W (R n)) atTop (𝓝 J) := by
  have hl : Tendsto (fun n => H (R n) - 2 * loss (R n)) atTop (𝓝 J) := by
    simpa using h.sub (hd.const_mul 2)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hl h
    (fun n => sub_le_comm.mp (compare (R n)).2)
    (fun n => sub_nonneg.mp (compare (R n)).1)

lemma defect_lower {z : ℂ} {δ : ℝ} (hz : δ ≤ G z) :
    1 - exp (-2*δ) ≤ defect z := by
  have hp := norm_pos_iff.mpr (u_ne z)
  have h : log (‖u z‖^2) ≤ -2*δ := by
    rw [log_pow, Nat.cast_ofNat]
    unfold G at hz
    linarith
  exact sub_le_sub_left ((log_le_iff_le_exp (pow_pos hp 2)).mp h) _

theorem count (R : P) (δ : ℝ) :
    (((rootsOf R).filter (fun z => δ ≤ G z)).card:ℝ) * (1 - exp (-2*δ)) ≤
      ∑ z ∈ rootsOf R, defect z := by
  have h := Finset.sum_le_sum (s:=(rootsOf R).filter (fun z => δ ≤ G z))
    fun z hz => defect_lower (Finset.mem_filter.mp hz).2
  rw [Finset.sum_const, nsmul_eq_mul] at h
  exact h.trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    (fun z _ _ => defect_nonneg z))

theorem proportion {R : ℕ → P} {δ : ℝ}
    (hd : Tendsto (fun n => loss (R n)) atTop (𝓝 0)) (hδ : 0 < δ) :
    Tendsto (fun n => (((rootsOf (R n)).filter (fun z => δ ≤ G z)).card:ℝ) /
      (R n).natDegree) atTop (𝓝 0) := by
  have hp : 0 < 1 - exp (-2*δ) := sub_pos.mpr (exp_lt_one_iff.mpr (by linarith))
  have hu : Tendsto (fun n => loss (R n) / (1 - exp (-2*δ))) atTop (𝓝 0) := by
    simpa using hd.div_const (1 - exp (-2*δ))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu
    (fun _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (fun n => ?_)
  rw [le_div_iff₀ hp, div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (count (R n) δ) (Nat.cast_nonneg _)

#print axioms SweepMetric.norm_u
#print axioms SweepMetric.beta_eq
#print axioms SweepMetric.compare
#print axioms SweepMetric.weil_limit
#print axioms SweepMetric.proportion
end SweepMetric

