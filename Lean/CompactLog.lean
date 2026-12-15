import CompactDual
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Removing lower cutoffs in logarithmic tests, including the zero set.
No integrability, diffuseness, or uniform small-ball bound is assumed. -/
noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
namespace CompactLog
variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [Nonempty X]
variable [MeasurableSpace X] [OpensMeasurableSpace X]
variable {μ : Measure X} [IsProbabilityMeasure μ]

def clip (g : X → ℝ) (n : ℕ) (x : X) := log (max (exp (-(n:ℝ))) (g x))

theorem remove {g : X → ℝ} (hg : Continuous g) (hn : ∀ x, 0 ≤ g x)
    (h : ∀ n, 0 ≤ ∫ x, clip g n x ∂μ) :
    (∀ᵐ x ∂μ, 0 < g x) ∧ Integrable (fun x => log (g x)) μ ∧
      0 ≤ ∫ x, log (g x) ∂μ := by
  obtain ⟨y,_,hy⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hg.continuousOn
  let C := max 1 (g y)
  have hC : 0 ≤ C := le_trans zero_le_one (le_max_left _ _)
  have hp (n : ℕ) (x : X) : 0 < max (exp (-(n:ℝ))) (g x) :=
    lt_max_of_lt_left (exp_pos _)
  have hc (n : ℕ) : Continuous (clip g n) :=
    (continuous_const.max hg).log fun x => (hp n x).ne'
  have hi (n : ℕ) : Integrable (clip g n) μ :=
    (hc n).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hu (n : ℕ) (x : X) : clip g n x ≤ C :=
    (log_le_self (hp n x).le).trans (max_le_max
      (exp_le_one_iff.mpr (neg_nonpos.mpr (Nat.cast_nonneg n))) (hy (mem_univ x)))
  let H := fun (n : ℕ) (x : X) => ENNReal.ofReal (C - clip g n x)
  let G := fun x => ⨆ n, H n x
  have hm (n : ℕ) : Measurable (H n) :=
    (continuous_const.sub (hc n)).measurable.ennreal_ofReal
  have hmono : Monotone H := by
    intro a b hab x
    exact ENNReal.ofReal_le_ofReal (sub_le_sub_left (log_le_log (hp b x)
      (max_le_max (exp_le_exp.mpr (neg_le_neg (Nat.cast_le.mpr hab))) le_rfl)) C)
  have hG : Measurable G := Measurable.iSup hm
  have hb : (∫⁻ x, G x ∂μ) ≤ ENNReal.ofReal C := by
    unfold G
    rw [lintegral_iSup hm hmono]
    refine iSup_le fun n => ?_
    have hh : 0 ≤ᵐ[μ] (fun x => C - clip g n x) :=
      Eventually.of_forall fun x => sub_nonneg.mpr (hu n x)
    unfold H
    rw [← ofReal_integral_eq_lintegral_ofReal (f := fun x => C - clip g n x) ((integrable_const C).sub (hi n)) hh,
      integral_sub (integrable_const C) (hi n), integral_const]
    simpa using ENNReal.ofReal_le_ofReal (sub_le_self C (h n))
  have hfin := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hb
  have hlt := ae_lt_top hG hfin
  have haz : ∀ᵐ x ∂μ, 0 < g x := by
    filter_upwards [hlt] with x hx
    by_contra! h0
    obtain ⟨n, hbig⟩ := exists_nat_gt (G x).toReal
    have hd := (ENNReal.ofReal_le_iff_le_toReal hx.ne).mp
      (show ENNReal.ofReal (C - clip g n x) ≤ G x from le_iSup (fun k => H k x) n)
    rw [clip,le_antisymm h0 (hn x),max_eq_left (exp_pos _).le,log_exp] at hd
    linarith
  have he : (fun x => C - (G x).toReal) =ᵐ[μ] (fun x => log (g x)) := by
    filter_upwards [haz] with x hx
    have ht : Tendsto (fun n : ℕ => exp (-(n:ℝ))) atTop (𝓝 0) :=
      tendsto_exp_neg_atTop_nhds_zero.comp tendsto_natCast_atTop_atTop
    obtain ⟨n, hsmall⟩ := (ht.eventually (gt_mem_nhds hx)).exists
    have heq : clip g n x = log (g x) := by rw [clip,max_eq_right hsmall.le]
    have hmax : G x = H n x := by
      refine le_antisymm (iSup_le fun k => ?_) (le_iSup (fun k => H k x) n)
      apply ENNReal.ofReal_le_ofReal
      apply sub_le_sub_left
      rw [heq]
      exact log_le_log hx (le_max_right _ _)
    rw [hmax]
    unfold H
    rw [ENNReal.toReal_ofReal (sub_nonneg.mpr (hu n x)),heq]
    ring
  have hint := integrable_toReal_of_lintegral_ne_top hG.aemeasurable hfin
  refine ⟨haz, ((integrable_const C).sub hint).congr he, ?_⟩
  rw [← integral_congr_ae he, integral_sub (integrable_const C) hint,
      integral_const,integral_toReal hG.aemeasurable hlt]
  have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top hb
  rw [ENNReal.toReal_ofReal hC] at hh
  simpa using sub_nonneg.mpr hh

#print axioms remove
end CompactLog
