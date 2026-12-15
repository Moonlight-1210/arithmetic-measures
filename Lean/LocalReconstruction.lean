import LocalRational
import LocalDualTest
import LocalRemove
import LocalConverse

/-!
Recover the full arithmetic constraints, including integrability and
zero mass at algebraic points, from rational polynomial fields.
The orbit version detects arbitrary strict deficits by the same countable
set of fields.
-/
noncomputable section
open Real Polynomial MeasureTheory TraceRoots TraceNormalize ChebUnit
open ChebStability SweepLimit SweepHeight SweepExceptional
open scoped Classical
namespace LocalReconstruction

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {A : ℝ}

theorem real (hs : μ.support ⊆ I) :
    Feasible μ A ↔ ∀ Q : ℝ[X], value (fun z : ℂ => aeval z Q) ≤ A + ∫ x : ℝ, Q.eval x ∂μ := by
  constructor
  · intro hf Q
    have h := ChebUnit.lower Q.differentiable_aeval hf
    unfold objective at h
    simp_rw [LocalExpose.real_eval] at h
    rwa [add_comm]
  intro h
  refine ⟨hs, RadialRepair.all_tests ?_⟩
  intro p hp
  exact LocalRemove.test hs hp (LocalDualTest.bound hs h hp)

theorem rational (hs : μ.support ⊆ I) :
    Feasible μ A ↔ ∀ Q : ℚ[X], value (fun z : ℂ => aeval z Q) ≤ A + ∫ x : ℝ, aeval x Q ∂μ := by
  rw [real hs]
  refine ⟨fun h Q => ?_, LocalRational.real hs⟩
  have hh := h (Q.map (algebraMap ℚ ℝ))
  simp_rw [aeval_map_algebraMap,eval_map_algebraMap] at hh
  exact hh

theorem recovered (hs : μ.support ⊆ I) (ha : Feasible μ A)
    (hmin : ∀ B : ℝ, Feasible μ B → A ≤ B) :
    IsLUB (Set.range (fun Q : ℚ[X] =>
      value (fun z : ℂ => aeval z Q) - ∫ x : ℝ, aeval x Q ∂μ)) A := by
  constructor
  · rintro _ ⟨Q,rfl⟩
    exact sub_le_iff_le_add.mpr ((rational hs).mp ha Q)
  intro B hb
  apply hmin
  apply (rational hs).mpr
  intro Q
  exact sub_le_iff_le_add.mp (hb ⟨Q,rfl⟩)

theorem separation (hs : μ.support ⊆ I) :
    ¬ Feasible μ A ↔ ∃ Q : ℚ[X],
      A + (∫ x : ℝ, aeval x Q ∂μ) < value (fun z : ℂ => aeval z Q) := by
  rw [rational hs]
  push Not
  rfl

variable {p : P}

theorem orbit (hp : Factor p) (T : ℝ) :
    (∃ F : ℂ → ℂ, Differentiable ℂ F ∧ T < deficit F p) ↔
      ∃ Q : ℚ[X], T < deficit (fun z : ℂ => aeval z Q) p := by
  let ν := SweepMix.mix p SweepDisk.β
  have hν : IsProbabilityMeasure ν := SweepMix.probability hp SweepDisk.probability
  have hs : ν.support ⊆ I := SweepMix.support hp SweepDisk.support
  constructor
  · rintro ⟨F,hF,h⟩
    have hn : ¬Feasible ν (H p + T) := by
      intro hf
      have hu := ChebUnit.lower hF hf
      unfold deficit score objective at h
      unfold objective ν at hu
      linarith
    obtain ⟨Q,hQ⟩ := (separation hs).mp hn
    refine ⟨Q,?_⟩
    let U := Q.map (algebraMap ℚ ℝ)
    have he : (fun z : ℂ => aeval z Q) = (fun z : ℂ => aeval z U) := by
      funext z
      rw [show U = _ from rfl,aeval_map_algebraMap]
    rw [he,deficit,score,objective]
    simp_rw [LocalExpose.real_eval]
    unfold U
    simp_rw [aeval_map_algebraMap,eval_map_algebraMap]
    unfold ν at hQ
    linarith
  rintro ⟨Q,hQ⟩
  refine ⟨_,?_,hQ⟩
  have h := (Q.map (algebraMap ℚ ℝ)).differentiable_aeval (𝕜 := ℂ)
  simp_rw [aeval_map_algebraMap] at h
  exact h

#print axioms LocalReconstruction.real
#print axioms rational
#print axioms recovered
#print axioms separation
#print axioms orbit
end LocalReconstruction
