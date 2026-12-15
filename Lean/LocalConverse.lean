import LocalBump

/-! A swept orbit avoiding the interval requires at most the correction
for its own integer test. This characterizes unbounded deficits, both
for entire fields and for fields given by real polynomials. -/
noncomputable section
open Real TraceRoots TraceNormalize ChebUnit SweepLimit SweepHeight
open Polynomial MeasureTheory Filter
open SweepExceptional (deficit)
open scoped Classical
namespace LocalConverse

variable {p : P}

theorem feasible (hp : Factor p) (hn : ∀ x ∈ I, aeval (x:ℂ) p ≠ 0)
    {A : ℝ} (ha : H p ≤ A)
    (ht : -(∫ x : ℝ, log ‖aeval (x:ℂ) p‖ ∂SweepMix.mix p SweepDisk.β) / p.natDegree ≤ A) :
    Feasible (SweepMix.mix p SweepDisk.β) A := by
  have hs : (SweepMix.mix p SweepDisk.β).support ⊆ I := SweepTests.supp hp
  have hμ := SweepMix.probability hp SweepDisk.probability
  refine ⟨hs, RadialRepair.all_tests ?_⟩
  intro q hq
  by_cases he : p = q
  · subst q
    have hae : ∀ᵐ x : ℝ ∂SweepMix.mix p SweepDisk.β, x ∈ I :=
      Filter.mem_of_superset Measure.support_mem_ae hs
    refine ⟨hae.mono fun x hx => hn x hx, ?_, ?_⟩
    · have hc : ContinuousOn (fun x : ℝ => log ‖aeval (x:ℂ) p‖) I :=
        (p.continuous_aeval.comp Complex.continuous_ofReal).norm.continuousOn.log
          (fun x hx => norm_ne_zero_iff.mpr (hn x hx))
      have hi : IntegrableOn (fun x : ℝ => log ‖aeval (x:ℂ) p‖) I
          (SweepMix.mix p SweepDisk.β) := hc.integrableOn_compact isCompact_Icc
      rwa [IntegrableOn,Measure.restrict_eq_self_of_ae_mem hae] at hi
    rw [div_le_iff₀ (ChebOrbit.pos hp)] at ht
    linarith
  obtain ⟨hz,hi,hb⟩ := SweepTests.test hp hq.irred.ne_zero (fun hd => he (hp.eq_of_dvd hq hd))
  refine ⟨hz,hi,le_trans ?_ hb⟩
  exact (mul_le_mul_of_nonneg_right (neg_le_neg ha) (Nat.cast_nonneg _)).trans
    (le_add_of_nonneg_right (div_nonneg (mul_nonneg (loss_nonneg p)
      (SweepTests.total_nonneg q)) (by norm_num)))

theorem feasible_iff (hp : Factor p) (hn : ∀ x ∈ I, aeval (x:ℂ) p ≠ 0)
    {A : ℝ} (ha : H p ≤ A) :
    Feasible (SweepMix.mix p SweepDisk.β) A ↔
      -(∫ x : ℝ, log ‖aeval (x:ℂ) p‖ ∂SweepMix.mix p SweepDisk.β) / p.natDegree ≤ A := by
  refine ⟨fun h => ?_,feasible hp hn ha⟩
  rw [div_le_iff₀ (ChebOrbit.pos hp)]
  linarith [(h.2.2.1 p hp.irred.ne_zero).2]

theorem bound (hp : Factor p) (hn : ∀ x ∈ I, aeval (x:ℂ) p ≠ 0)
    (F : ℂ → ℂ) (hF : Differentiable ℂ F) :
    deficit F p ≤ max 0
      (-(∫ x : ℝ, log ‖aeval (x:ℂ) p‖ ∂SweepMix.mix p SweepDisk.β) / p.natDegree - H p) := by
  let B := -(∫ x : ℝ, log ‖aeval (x:ℂ) p‖ ∂SweepMix.mix p SweepDisk.β) / p.natDegree
  have h := ChebUnit.lower hF (feasible hp hn (le_max_left _ B) (le_max_right _ _))
  change deficit F p ≤ max 0 (B - H p)
  rw [← sub_self (H p), max_sub_sub_right]
  unfold deficit score objective
  unfold objective at h
  linarith

theorem bounded (hp : Factor p) (hn : ∀ x ∈ I, aeval (x:ℂ) p ≠ 0) :
    ∃ C : ℝ, ∀ F : ℂ → ℂ, Differentiable ℂ F → deficit F p ≤ C :=
  ⟨_,bound hp hn⟩

theorem entire_iff (hp : Factor p) :
    (∃ x ∈ I, aeval (x:ℂ) p = 0) ↔
      ∀ T : ℝ, ∃ F : ℂ → ℂ, Differentiable ℂ F ∧ T < deficit F p := by
  constructor
  · rintro ⟨x,hx,he⟩
    exact LocalBump.force hp hx he
  intro h
  by_contra! hn
  obtain ⟨C,hc⟩ := bounded hp hn
  obtain ⟨F,hF,hg⟩ := h C
  exact hg.not_ge (hc F hF)

theorem poly_iff (hp : Factor p) :
    (∃ x ∈ I, aeval (x:ℂ) p = 0) ↔
      ∀ T : ℝ, ∃ Q : ℝ[X], T < deficit (fun z : ℂ => aeval z Q) p := by
  constructor
  · rintro ⟨x,hx,he⟩ T
    obtain ⟨A,n,_,h⟩ := LocalBump.force_bump hp hx he T
    let Q : ℝ[X] := C (-A) * (1 - (X - C x)^2)^n
    have heq : (fun z : ℂ => aeval z Q) = LocalBump.bump x A n := by
      funext z
      simp [Q,LocalBump.bump]
    exact ⟨Q,by rwa [heq]⟩
  intro h
  apply (entire_iff hp).mpr
  intro T
  obtain ⟨Q,hQ⟩ := h T
  exact ⟨_, Q.differentiable_aeval, hQ⟩

#print axioms feasible
#print axioms feasible_iff
#print axioms bound
#print axioms bounded
#print axioms entire_iff
#print axioms poly_iff
end LocalConverse
