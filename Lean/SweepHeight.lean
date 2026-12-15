import SweepBase
import ChebPair

/-! Northcott finiteness for the interval Green height using only
integer interpolation. The root norm estimate does not assume a box. -/
noncomputable section
open Real MeasureTheory Filter TraceRoots TraceNormalize SweepBase
open scoped Classical Topology
namespace SweepHeight

def H (R : P) : ℝ := (logLead R + ∑ z ∈ rootsOf R, G z) / R.natDegree

def loss (R : P) : ℝ := (∑ z ∈ rootsOf R, defect z) / R.natDegree

lemma loss_nonneg (R : P) : 0 ≤ loss R :=
  div_nonneg (Finset.sum_nonneg fun z _ => defect_nonneg z) (by positivity)

variable {R : P}

lemma nonneg (hR : Factor R) : 0 ≤ H R :=
  div_nonneg (add_nonneg (TraceArcsine.lead_nonneg hR.irred.ne_zero)
    (Finset.sum_nonneg fun z _ => G_nonneg z)) (by positivity)

lemma eval_bound (hR : Factor R) (k : ℕ) :
    |((R.eval (k:ℤ) : ℤ):ℝ)| ≤ exp (R.natDegree * (log (1+k:ℝ) + H R)) := by
  have he : Polynomial.aeval ((k:ℝ):ℂ) R = ((R.eval (k:ℤ) : ℤ):ℂ) := by
    rw [Complex.ofReal_natCast, Polynomial.aeval_def,
      Polynomial.eval₂_eq_eval_map, Polynomial.eval_natCast_map]
    rfl
  rw [← Complex.norm_intCast, ← he]
  by_cases hz : Polynomial.aeval ((k:ℝ):ℂ) R = 0
  · rw [hz,norm_zero]
    exact (exp_pos _).le
  have hn : (↑(k:ℝ):ℂ) ∉ rootsOf R := fun hw =>
    hz (Polynomial.mem_aroots.mp (by simpa [rootsOf] using hw : (↑(k:ℝ):ℂ) ∈ R.aroots ℂ)).2
  rw [← log_le_iff_le_exp (norm_pos_iff.mpr hz),(log_eval hR.irred.ne_zero hR.simple _ hn).2]
  have ht (z : ℂ) (hz : z ∈ rootsOf R) :
      log ‖(↑(k:ℝ):ℂ) - z‖ ≤ log (1+k:ℝ) + G z := by
    have hp : 0 < ‖(↑(k:ℝ):ℂ) - z‖ :=
      norm_pos_iff.mpr (sub_ne_zero.mpr fun h => hn (h.symm ▸ hz))
    refine le_trans ?_ (add_le_add le_rfl (max_log z))
    rw [← log_mul (by positivity) (by positivity)]
    apply log_le_log hp
    apply (norm_sub_le _ _).trans
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    nlinarith [le_max_right 1 ‖z‖,le_max_left 1 ‖z‖,Nat.cast_nonneg (α:=ℝ) k]
  have hb := Finset.sum_le_sum ht
  rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,count_roots hR.simple] at hb
  rw [H,mul_add,mul_div_cancel₀ _ (ChebOrbit.pos hR).ne']
  linarith

theorem degree {R : ℕ → P} {B : ℝ} (hR : ∀ n, Factor (R n)) (hinj : Function.Injective R)
    (ht : Tendsto (fun n => H (R n)) atTop (𝓝 B)) :
    Tendsto (fun n => ((R n).natDegree:ℝ)) atTop atTop := by
  refine tendsto_atTop.2 fun b => ?_
  obtain ⟨D,hD⟩ := exists_nat_gt b
  obtain ⟨M,hM⟩ := exists_nat_gt (exp (D * (log (1+D:ℝ) + (B+1))))
  let f (i : ℕ) (k : Fin D) := (R i).eval (k.val:ℤ)
  let A := {i | (R i).natDegree < D ∧ H (R i) ≤ B+1}
  have hs : (Set.univ.pi fun _ : Fin D => Set.Icc (-(M:ℤ)) M).Finite :=
    Set.Finite.pi (fun _ => Set.finite_Icc _ _)
  have ha : A.Finite := by
    refine Set.Finite.of_finite_image (f:=f) (hs.subset ?_) ?_
    · rintro _ ⟨i,hi,rfl⟩
      refine Set.mem_pi.mpr fun k _ => ?_
      have hb : |(((R i).eval (k.val:ℤ) : ℤ):ℝ)| ≤ (M:ℝ) := by
        refine (eval_bound (hR i) k.val).trans ((exp_le_exp.mpr ?_).trans hM.le)
        refine mul_le_mul (by exact_mod_cast hi.1.le) (add_le_add ?_ hi.2)
          (add_nonneg (log_nonneg (by simp)) (nonneg (hR i))) (by positivity)
        exact log_le_log (by positivity) (add_le_add_right (by exact_mod_cast k.isLt.le) _)
      change -(M:ℤ) ≤ (R i).eval (k.val:ℤ) ∧ (R i).eval (k.val:ℤ) ≤ (M:ℤ)
      exact_mod_cast abs_le.mp hb
    · intro i hi j hj he
      have hv : Function.Injective (fun k : Fin D => (k.val:ℤ)) := by
        intro k l h
        change (k.val:ℤ) = (l.val:ℤ) at h
        exact Fin.ext (by exact_mod_cast h)
      apply hinj
      apply Polynomial.eq_of_natDegree_lt_card_of_eval_eq _ _ hv (congrFun he)
      rw [Fintype.card_fin]
      exact max_lt hi.1 hj.1
  obtain ⟨N,hN⟩ := ha.bddAbove
  filter_upwards [eventually_gt_atTop N,ht.eventually (gt_mem_nhds
    (show B < B+1 by linarith))] with n hn hh
  have hg : D ≤ (R n).natDegree := le_of_not_gt fun h => hn.not_ge
    (hN (show n ∈ A from ⟨h,hh.le⟩))
  exact hD.le.trans (by exact_mod_cast hg)

#print axioms eval_bound
#print axioms degree
end SweepHeight
