import RadialEnergy
import ChebRate
import SweepLimit

/-!
Cross interaction of two repaired orbits. The cutoff on the mixed
integral is removed by polarization at the midpoint, which itself
satisfies the logarithmic tests with the average allowance.
-/
noncomputable section
open MeasureTheory Real Filter TraceRoots TraceNormalize ChebUnit
  TraceEmbedding TraceUniqueness SweepHeight SweepDouble RadialBase RadialRepair
open scoped Classical Topology

namespace RadialCross

variable {R S : P} {r : ℝ} {μ σ : Measure ℝ} {A D : ℝ}

lemma midpoint_clip [IsProbabilityMeasure μ] [IsProbabilityMeasure σ]
    (hμ : μ.support ⊆ I) (hσ : σ.support ⊆ I) (N : ℕ) :
    (∫ p, clip N p ∂μ.prod σ) =
      2 * (∫ p, clip N p ∂(mid μ σ).prod (mid μ σ)) -
      ((∫ p, clip N p ∂μ.prod μ) + (∫ p, clip N p ∂σ.prod σ))/2 := by
  have h₁ := SweepMix.prod_int hμ hμ (continuous_clip N)
  have h₂ := SweepMix.prod_int hμ hσ (continuous_clip N)
  have h₃ := SweepMix.prod_int hσ hμ (continuous_clip N)
  have h₄ := SweepMix.prod_int hσ hσ (continuous_clip N)
  have hswap : (∫ p, clip N p ∂σ.prod μ) = ∫ p, clip N p ∂μ.prod σ := by
    rw [integral_prod _ h₃, integral_prod_symm _ h₂]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only [clip,abs_sub_comm x y]
  rw [mid,Measure.prod_smul_left,Measure.prod_smul_right,Measure.add_prod,
    Measure.prod_add,Measure.prod_add,integral_smul_measure,integral_smul_measure,
    integral_add_measure (h₁.add_measure h₂) (h₃.add_measure h₄),integral_add_measure h₁ h₂,
    integral_add_measure h₃ h₄,hswap,smul_eq_mul,smul_eq_mul,ENNReal.toReal_inv]
  norm_num
  ring

theorem remove (hμ : Feasible μ A) (hσ : Feasible σ D) :
    Tendsto (fun N => ∫ p, clip N p ∂μ.prod σ) atTop
      (𝓝 (2*energy (mid μ σ) - (energy μ + energy σ)/2)) := by
  have := hμ.2.1
  have := hσ.2.1
  obtain ⟨ha,hi,_⟩ := ChebEnergy.log_energy_bound hμ.positive.le hμ.2
  obtain ⟨hb,hj,_⟩ := ChebEnergy.log_energy_bound hσ.positive.le hσ.2
  have hm := hμ.midpoint hσ
  obtain ⟨_,hk,_⟩ := ChebEnergy.log_energy_bound hm.positive.le hm.2
  have ht := ((SweepWeak.remove hk).const_mul 2).sub
    (((SweepWeak.remove hi).add (SweepWeak.remove hj)).div_const 2)
  exact ht.congr' (Eventually.of_forall fun N => (midpoint_clip hμ.1 hσ.1 N).symm)

lemma correction (hR : Factor R) (hS : Factor S) (hr : 0 < r) (hr1 : r < 1) :
    (if R = S then RadialEnergy.L (r^2)/R.natDegree else 0) ≤
      RadialEnergy.L r/R.natDegree + RadialEnergy.L r/S.natDegree := by
  by_cases he : R = S
  · subst S
    rw [if_pos rfl,← add_div,← two_mul]
    exact div_le_div_of_nonneg_right (sub_nonneg.mp (RadialEnergy.remainder hr hr1))
      (ChebOrbit.pos hR).le
  rw [if_neg he]
  have hn : 0 ≤ RadialEnergy.L r := by
    unfold RadialEnergy.L
    linarith [log_nonneg (show (1:ℝ) ≤ 4 by norm_num),
      log_nonpos (sub_nonneg.mpr hr1.le) (sub_le_self 1 hr.le)]
  exact add_nonneg (div_nonneg hn (ChebOrbit.pos hR).le) (div_nonneg hn (ChebOrbit.pos hS).le)

theorem cross (hR : Factor R) (hS : Factor S) (hr : 0 < r) (hr1 : r < 1) :
    pairCost R S + loss R * loss S / 8 ≤
      2 * (energy (mid (SweepMix.mix R (ν r)) (SweepMix.mix S (ν r))) +
        2 * (((H R + cost r R) + (H S + cost r S))/2)) := by
  have hμ := RadialRepair.feasible hR hr hr1
  have hσ := RadialRepair.feasible hS hr hr1
  have ha := (ChebEnergy.log_energy_bound hμ.positive.le hμ.2).2.2
  have hb := (ChebEnergy.log_energy_bound hσ.positive.le hσ.2).2.2
  have hu := (remove hμ hσ).add_const ((H R + cost r R) + (H S + cost r S))
  have hl : pairCost R S + loss R * loss S / 8 ≤
      2 * energy (mid (SweepMix.mix R (ν r)) (SweepMix.mix S (ν r))) -
      (energy (SweepMix.mix R (ν r)) + energy (SweepMix.mix S (ν r)))/2 +
      ((H R + cost r R) + (H S + cost r S)) := by
    apply ge_of_tendsto hu
    refine Eventually.of_forall fun N => ?_
    unfold pairCost height
    linarith [RadialEnergy.finite hR hS hr hr1 N, correction hR hS hr hr1]
  linarith

#print axioms midpoint_clip
#print axioms remove
#print axioms cross
end RadialCross
