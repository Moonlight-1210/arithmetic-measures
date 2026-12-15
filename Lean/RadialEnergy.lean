import RadialRepair
import RadialPair
import SweepWeak
import ChebPair

/-!
Energy gain from radial regularization. The finite comparison applies
to two orbits before passage to the limit in the clipped kernel.
The one-orbit estimate keeps both the leading coefficient and the
difference between the two diagonal charges.
-/

noncomputable section
open MeasureTheory Filter Real TraceRoots TraceNormalize SweepBase SweepHeight
  SweepDouble RadialBase RadialRepair
open scoped Classical Topology
namespace RadialEnergy

variable {R S : P} {r : ℝ}

def L (r : ℝ) := log 4 - 2*log (1-r)

lemma remainder (hr : 0 < r) (hr1 : r < 1) : 0 ≤ 2*L r - L (r^2) := by
  have h : log (1-r) ≤ log (1-r^2) :=
    log_le_log (sub_pos.mpr hr1) (by nlinarith)
  unfold L
  linarith [log_nonneg (show (1:ℝ) ≤ 4 by norm_num),
    log_nonpos (sub_nonneg.mpr hr1.le) (sub_le_self 1 hr.le)]

lemma correction (hR : Factor R) (hS : Factor S) (c : ℝ) :
    (∑ z ∈ rootsOf R, ∑ w ∈ rootsOf S, if z = w then c else 0) =
      (if R = S then (S.natDegree:ℝ)*c else 0) := by
  simp only [Finset.sum_ite_eq]
  by_cases h : R = S
  · subst S
    rw [if_pos rfl,Finset.sum_congr rfl (fun z hz => if_pos hz :
      ∀ z ∈ rootsOf R, (if z ∈ rootsOf R then c else 0) = c),
      Finset.sum_const,nsmul_eq_mul,count_roots hR.simple]
  rw [if_neg h]
  exact Finset.sum_eq_zero fun z hz => if_neg (Finset.disjoint_left.mp (hR.disjoint hS h) hz)

theorem finite (hR : Factor R) (hS : Factor S) (hr : 0 < r) (hr1 : r < 1) (N : ℕ) :
    TraceRepulsion.pair R S + logLead R / R.natDegree + logLead S / S.natDegree +
      loss R * loss S / 8 + L r / R.natDegree + L r / S.natDegree -
      (if R = S then L (r^2) / R.natDegree else 0) ≤
      (∫ p, clip N p ∂(SweepMix.mix R (ν r)).prod (SweepMix.mix S (ν r))) +
        (H R + cost r R) + (H S + cost r S) := by
  have hd := ChebOrbit.pos hR
  have he := ChebOrbit.pos hS
  have hk := RadialKernel.bound (pow_pos hr 2) (show r^2 < 1 by nlinarith)
  have ht := Finset.sum_le_sum (s:=rootsOf R) fun z _ =>
    Finset.sum_le_sum (s:=rootsOf S) fun w _ => (hk z w).trans (RadialBase.pair hr hr1 z w N)
  simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_const,
    nsmul_eq_mul,count_roots hR.simple,count_roots hS.simple,← Finset.sum_div,
    ← Finset.mul_sum,← Finset.sum_mul,correction hR hS,log_pow,Nat.cast_ofNat] at ht
  rw [SweepMix.prod_integral hR hS (RadialBase.probability r) (RadialBase.support r)
    (continuous_clip N)]
  unfold TraceRepulsion.pair loss H cost L
  split_ifs at ht ⊢ <;> field_simp <;> linarith

theorem gain_exact (hR : Factor R) (hr : 0 < r) (hr1 : r < 1) :
    log |(R.discr : ℝ)| / (R.natDegree:ℝ)^2 + loss R ^ 2 / 8 +
      2*logLead R / (R.natDegree:ℝ)^2 + (2*L r - L (r^2)) / R.natDegree ≤
      TraceEmbedding.energy (SweepMix.mix R (ν r)) + 2*(H R + cost r R) := by
  have hf := RadialRepair.feasible hR hr hr1
  have := hf.2.1
  obtain ⟨hd,hi,_⟩ := ChebEnergy.log_energy_bound hf.positive.le hf.2
  apply ge_of_tendsto ((SweepWeak.remove hi).add_const (2*(H R + cost r R)))
  refine Eventually.of_forall fun N => ?_
  have hu := finite hR hR hr hr1 N
  rw [if_pos rfl] at hu
  rw [sub_div,mul_div_assoc (2:ℝ) (L r),sq (loss R)]
  linarith [ChebPair.discr_eq hR]

theorem gain (hR : Factor R) (hr : 0 < r) (hr1 : r < 1) :
    log |(R.discr : ℝ)| / (R.natDegree:ℝ)^2 + loss R ^ 2 / 8 ≤
      TraceEmbedding.energy (SweepMix.mix R (ν r)) + 2*(H R + cost r R) := by
  have ha := TraceArcsine.lead_nonneg hR.irred.ne_zero
  exact (le_add_of_nonneg_right (show 0 ≤ 2*logLead R / (R.natDegree:ℝ)^2 by positivity)).trans
    ((le_add_of_nonneg_right (div_nonneg (remainder hr hr1) (Nat.cast_nonneg _))).trans
      (gain_exact hR hr hr1))

#print axioms finite
#print axioms gain_exact
#print axioms gain
end RadialEnergy
