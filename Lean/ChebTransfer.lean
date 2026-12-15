import ChebOrbit
import ChebSweep
import ChebEnergy

/-!
A finite orbit with arbitrary complex roots. Given the potential
comparison and shifted integer tests on a swept real probability, the
same upper bound pays for the log discriminant and energy distance.
-/
noncomputable section
open MeasureTheory Real Filter TraceEmbedding TraceNormalize TraceRoots
open scoped Classical
namespace ChebOrbit

theorem transfer {R : P} {L B : ℝ} (hR : Factor R) (hL : 0 ≤ L)
    {ν : Measure ℝ} (hB : 0 ≤ H R L + B) (hm : ChebEnergy.Tests ν (H R L + B))
    (hs : ∀ᵐ x ∂emb ν, ChebSweep.U (σ R L) x ≤ ChebSweep.U (emb ν) x + B) :
    0 ≤ LogKernel.gap (emb ν) (σ R L) ∧
    LogKernel.gap (emb ν) (σ R L) + log |(R.discr:ℝ)| / (R.natDegree:ℝ)^2 ≤
      TraceEmbedding.energy ν + 2 * (H R L + B) := by
  have := hm.1
  have := probability hR L
  have := diffuse R L
  obtain ⟨ha,hi,_⟩ := ChebEnergy.log_energy_bound hB hm
  have ht : Integrable (fun x => log (LogKernel.d x)) (emb ν) := by
    have hf : Measurable (fun x => log (LogKernel.d x)) := by unfold LogKernel.d; fun_prop
    rw [emb,integrable_map_measure hf.aestronglyMeasurable Complex.measurable_ofReal.aemeasurable]
    exact ChebEnergy.log_int hm
  have hg := emb_good hi
  have hreg : LogKernel.RegularPair (emb ν) (σ R L) :=
    ⟨ht,log_moment R L,hg,good R L,
      LogKernel.cross_good _ _ ht (log_moment R L) hg (good R L),by simp⟩
  have hb := ChebSweep.transfer hreg hs (energy_nn hR hL)
    (le_refl (LogKernel.energy (emb ν) (emb ν) + 2*(H R L + B)))
  rw [← emb_energy]
  exact ⟨hb.1,(add_le_add_right (energy hR hL) _).trans hb.2.1⟩

#print axioms transfer
end ChebOrbit
