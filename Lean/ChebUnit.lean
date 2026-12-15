import ChebStability
import ChebMidpoint
import ChebBlock
import ChebAverage
import ChebMain

/-!
The weighted norm threshold on [0,1]. This file isolates the complex
neighbourhood estimate needed for rigidity and supplies every other
input from integer polynomials and real probability measures.
-/
noncomputable section
open Real MeasureTheory Filter TraceRoots TraceEmbedding TraceUniqueness
open Polynomial ChebStability
open scoped Classical

namespace ChebUnit

abbrev I := Set.Icc (0:ℝ) 1

def value (F : ℂ → ℂ) := sInf (ChebMain.levels I (field F))

def Feasible (μ : Measure ℝ) (H : ℝ) := μ.support ⊆ I ∧ ChebEnergy.Tests μ H

def objective (F : ℂ → ℂ) (μ : Measure ℝ) (H : ℝ) := (∫ x, field F x ∂μ) + H

def Attains (F : ℂ → ℂ) (μ : Measure ℝ) (H : ℝ) :=
  Feasible μ H ∧ objective F μ H = value F

def Extension (F : ℂ → ℂ) (C : ℝ) : Prop :=
  ∀ (p : P) (b : ℝ), (∀ x ∈ I, ‖aeval (x:ℂ) p‖ ≤ exp ((field F x - b)*p.natDegree)) →
    ∀ x ∈ I, ∀ t : ℝ, 0 ≤ t → t ≤ 1 → ∀ z : ℂ, ‖z-(x:ℂ)‖ ≤ t^2 →
      ‖aeval z p‖ ≤ exp ((field F x - b + C*t)*p.natDegree)

variable {μ ν : Measure ℝ} {F : ℂ → ℂ} {H J b C : ℝ}

lemma Feasible.ae (h : Feasible μ H) : ∀ᵐ x ∂μ, x ∈ I :=
  Filter.mem_of_superset Measure.support_mem_ae h.1

lemma Feasible.positive (h : Feasible μ H) : 0 < H :=
  (log_pos (show (1:ℝ) < 2 by norm_num)).trans
    (ChebValue.unit_strict.trans_le ((ChebValue.interval_min zero_lt_one).2
      (ChebCertificate.lower isCompact_Icc h.2 h.1)))

lemma Feasible.integrable (h : Feasible μ H) (hF : Differentiable ℂ F) :
    Integrable (field F) μ := by
  have := h.2.1
  have hi : IntegrableOn (field F) I μ :=
    (continuous_field hF).continuousOn.integrableOn_compact isCompact_Icc
  rwa [IntegrableOn,Measure.restrict_eq_self_of_ae_mem h.ae] at hi

lemma minimum (hF : Differentiable ℂ F) :
    IsLeast (ChebMain.levels I (field F)) (value F) ∧
    ∃ (μ : Measure ℝ) (H : ℝ), Attains F μ H := by
  obtain ⟨ρ,H,_,ht,hmin,_⟩ := ChebMain.unit_minimum (continuous_field hF)
  have he : value F = H + ChebWeighted.avg ρ (field F) := hmin.csInf_eq
  rw [he]
  refine ⟨hmin,(ρ : Measure I).map Subtype.val,H,⟨?_,ChebCertificate.push ht⟩,?_⟩
  · apply Measure.support_subset_of_isClosed isClosed_Icc
    exact (ae_map_iff measurable_subtype_coe.aemeasurable measurableSet_Icc).mpr
      (Eventually.of_forall fun x : I => x.property)
  unfold objective
  rw [integral_map measurable_subtype_coe.aemeasurable
    (continuous_field hF).measurable.aestronglyMeasurable,add_comm]
  exact he.symm

lemma below (hF : Differentiable ℂ F) (hb : b < value F) :
    ∃ p : P, p ≠ 0 ∧ 0 < p.natDegree ∧
      ∀ x ∈ I, ‖aeval (x:ℂ) p‖ ≤ exp ((field F x - b)*p.natDegree) := by
  have h : ¬ ChebWeighted.Lower I (fun x => b - field F x) :=
    fun hh => hb.not_ge ((minimum hF).1.2 (show b ∈ ChebMain.levels I (field F) from hh))
  unfold ChebWeighted.Lower at h
  push Not at h
  obtain ⟨p,hp,hu⟩ := h
  have hlt (x) (hx : x ∈ I) : ‖aeval (x:ℂ) p‖ < exp ((field F x - b)*p.natDegree) := by
    have hh := hu x hx
    rw [ChebWeighted.normAt] at hh
    rw [← neg_sub b,neg_mul,exp_neg,inv_eq_one_div,lt_div_iff₀ (exp_pos _),mul_comm]
    exact hh
  have hd : 0 < p.natDegree := by
    obtain ⟨x,hx,hup⟩ := ChebValue.feasible zero_lt_one p hp
    have hlow := hlt x hx
    by_contra! hh
    simp only [Nat.eq_zero_of_le_zero hh,Nat.cast_zero,mul_zero] at hup hlow
    exact hlow.not_ge hup
  exact ⟨p,hp,hd,fun x hx => (hlt x hx).le⟩

theorem lower (hF : Differentiable ℂ F) (ht : Feasible μ H) :
    value F ≤ objective F μ H := by
  have := ht.2.1
  by_contra! hh
  obtain ⟨b,hb,hb'⟩ := exists_between hh
  obtain ⟨p,hp,hd,hu⟩ := below hF hb'
  have hi := ((ht.integrable hF).sub (integrable_const b)).mul_const (p.natDegree:ℝ)
  obtain ⟨hp₁,hp₂⟩ := ht.2.2.1 p hp
  have hle : (fun x : ℝ => log ‖aeval (x:ℂ) p‖) ≤ᵐ[μ]
      (fun x => (field F x - b) * p.natDegree) := by
    filter_upwards [ht.ae,ht.2.2.2 p hp] with x hx hn
    exact (log_le_iff_le_exp (norm_pos_iff.mpr hn)).mpr (hu x hx)
  have hv := hp₂.trans (integral_mono_ae hp₁ hi hle)
  simp only [Pi.sub_apply] at hv
  rw [integral_mul_const,integral_sub (ht.integrable hF) (integrable_const _),
    integral_const,probReal_univ,one_smul] at hv
  have hv' := le_of_mul_le_mul_right hv (Nat.cast_pos.mpr hd)
  unfold objective at hb
  linarith

/-- The only analytic input to this reduction is the estimate on a
complex neighbourhood of the interval, uniform in the actual degree. -/
theorem sharp (hF : Differentiable ℂ F) (he : Extension F C) :
    ∃ M : ℝ, Sharp 0 1 F (value F) C M := by
  obtain ⟨z,_,hz⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr zero_le_one)
    (continuous_field hF).continuousOn
  refine ⟨field F z - (value F - 1),?_⟩
  intro b hb
  let d := max b (value F-1)
  have hd : d < value F := max_lt hb (by linarith)
  obtain ⟨p,hp,hdeg,hu⟩ := below hF hd
  obtain ⟨B,hm,hv⟩ := ChebBlock.normalized hp hdeg
  have hn := fun q hq => (B.factor q hq).irred.ne_zero
  have hs := fun q hq => (B.factor q hq).simple
  have hpos := (show (0:ℝ) < p.natDegree by exact_mod_cast hdeg)
  have hbound (w : ℂ) (hr : TraceMajorant.regular B.s w) {t : ℝ}
      (ht : ‖aeval w p‖ ≤ exp (t*p.natDegree)) : B.value w ≤ t :=
    (hv w hr).2.trans ((div_le_iff₀ hpos).mpr
      ((log_le_iff_le_exp (norm_pos_iff.mpr (hv w hr).1)).mpr ht))
  refine ⟨⟨B.s,B.w,hn,hs,fun p hp q hq => (B.factor p hp).disjoint (B.factor q hq),
    B.pos,fun q hq => (B.factor q hq).degree,hm,?_,?_⟩⟩
  · intro x hx hr
    exact (hbound x hr (hu x hx)).trans (sub_le_sub (hz hx) (le_max_right _ _))
  intro x hx t ht ht'
  refine ChebAverage.bound hn hs B.w ht ?_
  intro u hux hr
  exact (hbound u hr (he p d hu x hx t ht.le ht' u hux.le)).trans
    (add_le_add_left (sub_le_sub_left (le_max_left _ _) _) _)

#print axioms minimum
#print axioms lower
#print axioms sharp
end ChebUnit
end
