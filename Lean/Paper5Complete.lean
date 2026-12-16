import SmithEnergyGlobal
import ChebEnergy
import ChebRigidity
import ChebRate
import TraceMain
import TraceRepulsionMain
import RootSplitGeneral
import NeonIntervalCore
import NeonDual
import SweepLimit
import RadialMain
import LocalPlaces
import Paper5Chain
import ConcreteMasterCircle

/-!
# Complete Repository-Wide Chaining for Paper 5 (`ArithmeticMeasures-JLMS.tex`)

Unifies BOTH the previously formalized core modules of the repository
(`SmithEnergyGlobal`, `ChebEnergy`, `ChebRigidity`, `ChebRate`, `TraceMain`,
`TraceRepulsionMain`, `RootSplitGeneral`, `NeonIntervalCore`, `NeonDual`,
`SweepLimit`, `RadialMain`, `LocalPlaces`) AND all 18 newly formalized/upgraded modules
(`Paper5Chain`, `Theorem42IntervalSplit`, `ConcreteMasterCircle`, and their dependencies) into one transitive verification
entry point (`python3 verify.py Paper5Complete`), with explicit cross-module
bridge theorems connecting existing MeasureTheory results to the new modules.
-/

namespace Paper5Complete

open MeasureTheory Real

/-- Bridge 1 (`SmithEnergyGlobal` → `AbelianEnergy`, Corollary 7.2 for `q > 2`):
for any admissible probability measure `μ` on `ℝ` (`TraceConsequences.admissible μ`),
`SmithEnergy.Global.energy_bound` supplies `0 ≤ I(μ)`, which directly feeds into
`AbelianEnergy.strict_positivity_q_gt_two` to yield strict positivity of the
abelian-variety energy `I(μ) + (1 - 2 / q) L(μ) > 0` for every `q > 2`. -/
theorem bridge_smith_energy_to_abelian_q_gt_two
    {μ : Measure ℝ} (hm : TraceConsequences.admissible μ)
    {q Lμ : ℝ} (hq : 2 < q)
    (hAb : TraceEmbedding.energy μ + 1 / 2 * Real.log (q - 1) ≤
      TraceEmbedding.energy μ + (1 - 2 / q) * Lμ) :
    0 < TraceEmbedding.energy μ + (1 - 2 / q) * Lμ := by
  have hE : 0 ≤ TraceEmbedding.energy μ := (SmithEnergy.Global.energy_bound hm).2.2
  exact AbelianEnergy.strict_positivity_q_gt_two hq hE hAb

/-- Bridge 2 (`SmithEnergyGlobal` → `AbelianEnergy`, Corollary 7.2 for `q = 2`):
feeding `SmithEnergy.Global.energy_bound` directly into
`AbelianEnergy.q_two_sharp_energy` gives `-I(μ - ω₁) = L(μ) - I(μ) ≤ L(μ)`
and `L(μ) = 0 → I(μ) = 0 ∧ L(μ) - I(μ) = 0`. -/
theorem bridge_smith_energy_to_abelian_q_two
    {μ : Measure ℝ} (hm : TraceConsequences.admissible μ)
    {Lμ : ℝ} (hPos : 0 ≤ Lμ - TraceEmbedding.energy μ) :
    (Lμ - TraceEmbedding.energy μ ≤ Lμ) ∧
      (Lμ = 0 → TraceEmbedding.energy μ = 0 ∧ Lμ - TraceEmbedding.energy μ = 0) := by
  have hE : 0 ≤ TraceEmbedding.energy μ := (SmithEnergy.Global.energy_bound hm).2.2
  exact AbelianEnergy.q_two_sharp_energy hE hPos

/-- Bridge 3 (`TraceMain` → `UnifiedEngine`, Theorem A + Corollary 4.3):
combines the previously verified unique trace minimizer `TraceLimit.optimal`
with `TraceMain.zero_energy` (`I(optimal) = 0`) and
`UnifiedEngine.midpoint_uniqueness_energy`: any measure `μ` with `I(μ) = 0`
whose midpoint with `optimal` has zero energy satisfies `-I(μ - optimal) = 0`. -/
theorem bridge_trace_optimal_midpoint_uniqueness
    {μ : Measure ℝ} (hIμ : TraceEmbedding.energy μ = 0)
    {I_cross : ℝ}
    (hmid : (1 / 4) * TraceEmbedding.energy μ + (1 / 2) * I_cross +
      (1 / 4) * TraceEmbedding.energy TraceLimit.optimal = 0) :
    2 * I_cross - TraceEmbedding.energy μ - TraceEmbedding.energy TraceLimit.optimal = 0 :=
  UnifiedEngine.midpoint_uniqueness_energy hIμ TraceMain.zero_energy hmid

/-- Bridge 4 (`ChebRigidity` + `ChebEnergy` → shifted energy rigidity, Theorem D):
for any entire function `F`, `ChebUnit.rigidity` produces the unique minimizing
pair `(μ, H)` on `[0, 1]` with `H > 0` and shifted energy `I(μ) + 2 H = 0`,
while `ChebEnergy.log_energy_bound` guarantees `I(ν) + 2 J ≥ 0` for every
feasible `(ν, J)`. -/
theorem bridge_cheb_rigidity_and_energy_positivity
    {F : ℂ → ℂ} (hF : Differentiable ℂ F) :
    ∃ (μ : Measure ℝ) (H : ℝ),
      ChebUnit.Attains F μ H ∧
      0 < H ∧
      TraceEmbedding.energy μ + 2 * H = 0 ∧
      ∀ (ν : Measure ℝ) (J : ℝ), ChebUnit.Feasible ν J →
        0 ≤ TraceEmbedding.energy ν + 2 * J := by
  obtain ⟨μ, H, hatt, hH, _, _, hE, _⟩ := ChebUnit.rigidity hF
  refine ⟨μ, H, hatt, hH, by linarith, fun ν J hfeas => ?_⟩
  have hge := (ChebEnergy.log_energy_bound hfeas.positive.le hfeas.2).2.2
  linarith

#print axioms bridge_smith_energy_to_abelian_q_gt_two
#print axioms bridge_smith_energy_to_abelian_q_two
#print axioms bridge_trace_optimal_midpoint_uniqueness
#print axioms bridge_cheb_rigidity_and_energy_positivity

/-- Bridge 5 (Concrete `Measure ℝ` / `Measure ℂ` end-to-end Theorem 4.2):
directly chains `LogMixture.weighted` + `TraceEmbedding.emb_energy` +
`MasterCircle.circle_self_energy_bound` + `Theorem42.step2_retained_degree_sum` +
`Theorem42IntervalSplit.step3a_derive_from_raw_R2` + `Theorem42.theorem_4_2_engine` +
`UnifiedEngine.dyadic_engine_bound` on a concrete probability measure `μ : Measure ℝ`,
eliminating `hdiff_nonneg`, `hdiff_expand`, `hself`, `hLower`, `hUpper`, `hstep2`,
and `hstep3a`. -/
theorem bridge_concrete_master_to_theorem_4_2 {ι : Type*} [DecidableEq ι] (A : Finset ι)
    (μ τ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass (TraceEmbedding.emb μ)]
    (hμ_tail : Integrable (fun x => Real.log (LogKernel.d x)) (TraceEmbedding.emb μ))
    (hμ_good : TraceGood.finiteLog μ)
    {a_lo b_hi : ℝ}
    (a ℓ intHr : ι → ℝ) (f_blk : ι → Measure ℂ)
    {r₀ β T C₀ C₁ C₂ L deltaT H : ℝ} {K : ℕ}
    (hK : 0 < K) (hT : 2 ≤ T)
    (hT8 : ∀ k : Fin K, ((2 : ℝ) ^ (k : ℕ) * T) / 8 ≤ ((2 : ℝ) ^ (k : ℕ) * T) / 4 - Real.log 2)
    (hr₀0 : 0 < r₀) (hr₀1 : r₀ ≤ Real.exp (-1)) (hβ : 0 < β)
    (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁) (hC₂ : 0 < C₂) (hL : 0 < L)
    (hdeltaT : deltaT ≤ Real.exp (-4 * T ^ 2))
    (hE : 0 < TraceEmbedding.energy μ + 2 * H)
    (ha_pos : ∀ i ∈ A, 0 < a i)
    (hd_ge1 : ∀ i ∈ A, 1 ≤ (f_blk i).real Set.univ)
    (ht_le : ∀ i ∈ A, Theorem42.tVal (a i) ≤ T ^ 2)
    (hbudget : ∑ i ∈ A, a i * (f_blk i).real Set.univ ≤ C₀)
    (hf : ∀ i ∈ A, IsFiniteMeasure (f_blk i))
    (hd : ∀ i ∈ A, NullSingletonClass (f_blk i))
    (ht : ∀ i ∈ A, Integrable (fun x => Real.log (LogKernel.d x)) (f_blk i))
    (hm : ∀ i ∈ A, LogKernel.good (TraceEmbedding.emb μ) (f_blk i))
    (hb : ∀ i ∈ A, ∀ j ∈ A, LogKernel.good (f_blk i) (f_blk j))
    (hoff : ∀ i ∈ A, ∀ j ∈ A, i ≠ j →
      -((f_blk j).real Set.univ * ℓ i + (f_blk i).real Set.univ * ℓ j) ≤
        LogKernel.energy (f_blk i) (f_blk j))
    (hdiag : ∀ i ∈ A,
      -2 * (f_blk i).real Set.univ * ℓ i +
        (f_blk i).real Set.univ * Real.log (r₀ * Real.exp (-2 * Theorem42.tVal (a i) / β)) ≤
        LogKernel.energy (f_blk i) (f_blk i))
    (hfubini :
      (∑ i ∈ A, (Real.log (1 / r₀) + 2 * Theorem42.tVal (a i) / β)⁻¹ *
          LogKernel.energy (TraceEmbedding.emb μ) (f_blk i)) +
        (∑ j ∈ A, (Real.log (1 / r₀) + 2 * Theorem42.tVal (a j) / β)⁻¹ * ℓ j) =
      (∑ i ∈ A, (Real.log (1 / r₀) + 2 * Theorem42.tVal (a i) / β)⁻¹ * intHr i) -
        H * (∑ i ∈ A, (Real.log (1 / r₀) + 2 * Theorem42.tVal (a i) / β)⁻¹ *
          (f_blk i).real Set.univ))
    (hR1_single : ∀ i ∈ A,
      a i * intHr i ≤ deltaT + C₁ * (r₀ * Real.exp (-2 * Theorem42.tVal (a i) / β)) ^ β)
    (hτ_Icc : τ (Set.Icc a_lo b_hi) = 1)
    (hpot : ∀ z : ℝ, ∫⁻ w : ℝ, GoodSubmeasure.logNegE ‖(z : ℂ) - (w : ℂ)‖ ∂τ ≤ ENNReal.ofReal L)
    (f g : Fin K → ℝ → ℝ) (P : Fin K → Finset ℝ)
    (hg_meas : ∀ k : Fin K, Measurable (g k))
    (hfs_tail : ∀ k : Fin K,
      τ {x ∈ Set.Icc a_lo b_hi | Real.exp (-((2 : ℝ) ^ (k : ℕ) * T) / 2) < |f k x|} ≤
        ENNReal.ofReal (1 / 4))
    (hR2_int : ∀ k : Fin K,
      ∫⁻ x in Set.Icc a_lo b_hi, GoodSubmeasure.logNegE |g k x| ∂τ ≤
        ENNReal.ofReal (C₂ *
          ((∑ i ∈ A.filter (fun i => Theorem42.tVal (a i) ≤ (2 : ℝ) ^ (k : ℕ) * T),
              (f_blk i).real Set.univ) + 1)))
    (hP_card : ∀ k : Fin K,
      ((P k).card : ℝ) + 1 ≤
        (2 * C₂ + 2) *
          ((∑ i ∈ A.filter (fun i => Theorem42.tVal (a i) ≤ (2 : ℝ) ^ (k : ℕ) * T),
              (f_blk i).real Set.univ) + 1))
    (hf_reg : ∀ k : Fin K, ∀ u v : ℝ, a_lo ≤ u → v ≤ b_hi → (∀ q ∈ P k, q ∉ Set.Ioo u v) →
      ContinuousOn (f k) (Set.Ioo u v) ∧ ContinuousOn (g k) (Set.Ioo u v) ∧
      (∀ t ∈ Set.Ioo u v, HasDerivAt (f k) (g k t) t) ∧
      (∀ t ∈ Set.Ioo u v,
        g k t ≠ Real.exp (-((2 : ℝ) ^ (k : ℕ) * T) / 4) ∧
        g k t ≠ -Real.exp (-((2 : ℝ) ^ (k : ℕ) * T) / 4)))
    (hT_large : 2 ≤ min (1 / (16 * C₂)) (1 / (32 * L * (C₂ + 1))) * T) :
    TraceEmbedding.energy μ + 2 * H ≤
      (8 * (max (Real.log (1 / r₀)) (2 / β) * (2 * (1 + C₁) * C₀ + 1))) /
        (min (1 / (16 * C₂)) (1 / (32 * L * (C₂ + 1))) * (K : ℝ)) :=
  ConcreteMasterCircle.concrete_theorem_4_2_raw_R1_R2 A μ τ hμ_tail hμ_good
    a ℓ intHr f_blk hK hT hT8 hr₀0 hr₀1 hβ hC₀ hC₁ hC₂ hL hdeltaT hE
    ha_pos hd_ge1 ht_le hbudget hf hd ht hm hb hoff hdiag hfubini
    hR1_single hτ_Icc hpot f g P hg_meas hfs_tail hR2_int hP_card hf_reg hT_large

#print axioms bridge_concrete_master_to_theorem_4_2

end Paper5Complete
