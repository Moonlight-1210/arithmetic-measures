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
# Complete Repository-Wide Chaining for Paper 5 (`ArithmeticMeasures.pdf`)

Unifies the previously verified core modules of the repository (directly citing
the interfaces from `SmithEnergyGlobal`, `ChebEnergy`, `ChebRigidity`, `TraceMain`,
`TraceEmbedding`, `WeightedEnergy`, `TraceCircleMeasure`, `LogKernel`, `TraceGood`,
and `TraceFull`, while transitively checking compilation compatibility with
`ChebRate`, `TraceRepulsionMain`, `RootSplitGeneral`, `NeonIntervalCore`,
`NeonDual`, `SweepLimit`, `RadialMain`, and `LocalPlaces`) together with all 20
Paper 5 formalization modules (`Paper5Chain`, `Theorem42IntervalSplit`,
`ConcreteMasterCircle`, `Lemma61CauchyPompeiu`, and their dependencies) into one
transitive verification entry point (`Paper5Complete`), with explicit cross-module
bridge theorems connecting existing MeasureTheory results to the new modules.
-/

namespace Paper5Complete

open MeasureTheory Real

/-- Bridge 1 (`SmithEnergyGlobal` → `AbelianEnergy`, Corollary 7.2(2) for `q > 2`):
for any admissible probability measure `μ` on `ℝ` (`TraceConsequences.admissible μ`),
`SmithEnergy.Global.energy_bound` supplies `0 ≤ I(μ)`, which directly feeds into
`AbelianEnergy.strict_positivity_q_gt_two` together with `I(μ) + (1/2) log(q - 1) ≤ L(μ)`
(eq. (7.1)) to yield strict positivity `0 < L(μ)` for every `q > 2`. -/
theorem bridge_smith_energy_to_abelian_q_gt_two
    {μ : Measure ℝ} (hm : TraceConsequences.admissible μ)
    {q Lμ : ℝ} (hq : 2 < q)
    (hAb : TraceEmbedding.energy μ + 1 / 2 * Real.log (q - 1) ≤ Lμ) :
    0 < Lμ := by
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

/-- Bridge 4 (`ChebRigidity` + `ChebEnergy` → shifted energy rigidity, Theorem E):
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

/-- Bridge 6 (Fully concrete circle-regularized end-to-end Theorem 4.2):
uses `ConcreteMasterCircle.concrete_circle_theorem_4_2_full` directly from discrete
separation axioms (1.3)–(1.4), unified `(R1)`, signed Bochner Step 1 admissibility,
and `(R2)`, eliminating `hoff`, `hdiag`, `hfubini`, `hfs_tail`, `hP_card`, `hstep3a`,
`hstep2`, `hLower`, `hUpper`, `hdiff_nonneg`, `hdiff_expand`, `hself`, and all
block-measure regularity hypotheses. -/
theorem bridge_concrete_circle_theorem_4_2_full {ι : Type*} [DecidableEq ι] (F_star : Finset ι)
    (μ τ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass (TraceEmbedding.emb μ)]
    (hμ_first : Integrable (fun x => ‖x‖) (TraceEmbedding.emb μ))
    (hμ_tail : Integrable (fun x => Real.log (LogKernel.d x)) (TraceEmbedding.emb μ))
    (hμ_good : TraceGood.finiteLog μ)
    {a_lo b_hi : ℝ}
    (a ℓ : ι → ℝ) (Z : ι → Finset ℂ)
    {r₀ β T C₀ C₁ C₂ L deltaT H : ℝ} {K : ℕ}
    (hK : 0 < K) (hT : 2 ≤ T)
    (hs_le_T2 : ∀ k : Fin K, (2 : ℝ) ^ (k : ℕ) * T ≤ T ^ 2)
    (hT8 : ∀ k : Fin K, ((2 : ℝ) ^ (k : ℕ) * T) / 8 ≤ ((2 : ℝ) ^ (k : ℕ) * T) / 4 - Real.log 2)
    (hr₀0 : 0 < r₀) (hr₀1 : r₀ ≤ Real.exp (-1)) (hβ : 0 < β) (hH : 0 ≤ H)
    (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁) (hC₂ : 0 < C₂) (hL : 0 < L)
    (hdeltaT_nn : 0 ≤ deltaT) (hdeltaT : deltaT ≤ Real.exp (-4 * T ^ 2))
    (hE : 0 < TraceEmbedding.energy μ + 2 * H)
    (ha_pos : ∀ i ∈ F_star, 0 < a i)
    (hℓ_nn : ∀ i ∈ F_star, 0 ≤ ℓ i)
    (hZ_ne : ∀ i ∈ F_star, 1 ≤ ((Z i).card : ℝ))
    (hbudget : ∑ i ∈ F_star, a i * ((Z i).card : ℝ) ≤ C₀)
    (hdisj : ∀ i ∈ F_star, ∀ j ∈ F_star, i ≠ j → Disjoint (Z i) (Z j))
    (hsep1 : ∀ i ∈ F_star, ∀ j ∈ F_star, i ≠ j →
      0 ≤ ((Z j).card : ℝ) * ℓ i + ((Z i).card : ℝ) * ℓ j +
        ∑ z ∈ Z i, ∑ w ∈ Z j, Real.log ‖z - w‖)
    (hsep2 : ∀ i ∈ F_star,
      0 ≤ 2 * ((Z i).card : ℝ) * ℓ i +
        ∑ z ∈ Z i, ∑ w ∈ (Z i).erase z, Real.log ‖z - w‖)
    (hR1 : ∀ S ⊆ F_star, ∀ r : ℝ, 0 < r → r ≤ r₀ →
      ∑ i ∈ S, a i * (∫ x : ℝ, ConcreteMasterCircle.regularizedConstraint (Z i) (ℓ i) r H x ∂μ) ≤
        deltaT + C₁ * r ^ β)
    (hτ_le : τ ≤ (2 : ENNReal) • μ)
    (hτ_Icc : τ (Set.Icc a_lo b_hi) = 1)
    (hpot : ∀ z : ℝ, ∫⁻ w : ℝ, GoodSubmeasure.logNegE ‖(z : ℂ) - (w : ℂ)‖ ∂τ ≤ ENNReal.ofReal L)
    (f g Δ S_s D_reg : Fin K → ℝ → ℝ)
    (hf_meas : ∀ k, Measurable (f k)) (hg_meas : ∀ k, Measurable (g k))
    (hΔ_int_able : ∀ k, Integrable (Δ k) μ)
    (hS_int_able : ∀ k, Integrable (S_s k) μ)
    (hf_eq : ∀ k x, f k x = Δ k x + S_s k x)
    (hΔ_nn : ∀ k x, 0 ≤ Δ k x) (hD_nn : ∀ k x, 0 ≤ D_reg k x)
    (hSD_eq : ∀ k x, S_s k x + D_reg k x =
      ∑ i ∈ F_star.filter (fun i => (2 : ℝ) ^ (k : ℕ) * T < Theorem42.tVal (a i)),
        a i * ConcreteMasterCircle.regularizedConstraint (Z i) (ℓ i)
          (r₀ * Real.exp (-((2 : ℝ) ^ (k : ℕ) * T) / β)) H x)
    (hS_adm : ∀ k, 0 ≤ ∫ x, S_s k x ∂μ)
    (hf_int : ∀ k, ∫ x, (Δ k x + S_s k x) ∂μ ≤ deltaT)
    (hR2_int : ∀ k : Fin K,
      ∫⁻ x in Set.Icc a_lo b_hi, GoodSubmeasure.logNegE |g k x| ∂τ ≤
        ENNReal.ofReal (C₂ *
          ((∑ i ∈ F_star.filter (fun i => Theorem42.tVal (a i) ≤ (2 : ℝ) ^ (k : ℕ) * T),
              ((Z i).card : ℝ)) + 1)))
    (P_poles P_pos P_neg : Fin K → Finset ℝ)
    (hpoles : ∀ k : Fin K, ((P_poles k).card : ℝ) ≤
      ∑ i ∈ F_star.filter (fun i => Theorem42.tVal (a i) ≤ (2 : ℝ) ^ (k : ℕ) * T), ((Z i).card : ℝ))
    (hpos : ∀ k : Fin K, ((P_pos k).card : ℝ) ≤
      C₂ * ((∑ i ∈ F_star.filter (fun i => Theorem42.tVal (a i) ≤ (2 : ℝ) ^ (k : ℕ) * T),
        ((Z i).card : ℝ)) + 1))
    (hneg : ∀ k : Fin K, ((P_neg k).card : ℝ) ≤
      C₂ * ((∑ i ∈ F_star.filter (fun i => Theorem42.tVal (a i) ≤ (2 : ℝ) ^ (k : ℕ) * T),
        ((Z i).card : ℝ)) + 1))
    (hf_reg : ∀ k : Fin K, ∀ u v : ℝ, a_lo ≤ u → v ≤ b_hi →
      (∀ q ∈ P_poles k ∪ P_pos k ∪ P_neg k, q ∉ Set.Ioo u v) →
      ContinuousOn (f k) (Set.Ioo u v) ∧ ContinuousOn (g k) (Set.Ioo u v) ∧
      (∀ t ∈ Set.Ioo u v, HasDerivAt (f k) (g k t) t) ∧
      (∀ t ∈ Set.Ioo u v,
        g k t ≠ Real.exp (-((2 : ℝ) ^ (k : ℕ) * T) / 4) ∧
        g k t ≠ -Real.exp (-((2 : ℝ) ^ (k : ℕ) * T) / 4)))
    (hT_large : 2 ≤ min (1 / (16 * C₂)) (1 / (32 * L * (C₂ + 1))) * T)
    (hT_step1 : ∀ k : Fin K,
      let s := (2 : ℝ) ^ (k : ℕ) * T
      let E₀ := (8 * (max (Real.log (1 / r₀)) (2 / β) * (2 * (1 + C₁) * C₀ + 1))) /
        (min (1 / (16 * C₂)) (1 / (32 * L * (C₂ + 1))) * (K : ℝ))
      2 * deltaT +
        4 * ((2 + 2 * C₁ + Real.log (1 / r₀) + s / β) / E₀) * Real.exp (-s) *
          (Real.log (1 / r₀) + s / β) +
        4 * (1 + C₁) * Real.exp (-s) ≤ (1 / 4) * Real.exp (-s / 2)) :
    TraceEmbedding.energy μ + 2 * H ≤
      (8 * (max (Real.log (1 / r₀)) (2 / β) * (2 * (1 + C₁) * C₀ + 1))) /
        (min (1 / (16 * C₂)) (1 / (32 * L * (C₂ + 1))) * (K : ℝ)) :=
  ConcreteMasterCircle.concrete_circle_theorem_4_2_full F_star μ τ hμ_first hμ_tail hμ_good
    a ℓ Z hK hT hs_le_T2 hT8 hr₀0 hr₀1 hβ hH hC₀ hC₁ hC₂ hL hdeltaT_nn hdeltaT hE
    ha_pos hℓ_nn hZ_ne hbudget hdisj hsep1 hsep2 hR1
    hτ_le hτ_Icc hpot f g Δ S_s D_reg hf_meas hg_meas hΔ_int_able hS_int_able hf_eq
    hΔ_nn hD_nn hSD_eq hS_adm hf_int hR2_int P_poles P_pos P_neg hpoles hpos hneg
    hf_reg hT_large hT_step1

#print axioms bridge_concrete_circle_theorem_4_2_full


/-- Bridge 7 (Complete Lemma 6.1 + Theorem C(1) exposed-face characterization):
wires `Paper5Chain.chain_lemma_6_1_full_exposed_face` directly into `Paper5Complete`,
eliminating `hcauchy`, `hae_cauchy`, `hdisj`, `m = 0`, `ρ(R°) = 0`, and `ρ(∂R) = 0`,
with a.e. `χ_h` smoothing hypotheses. -/
theorem bridge_lemma_6_1_full_exposed_face {ι : Type*}
    {x₁ x₂ y₁ y₂ a b lam intF_ν : ℝ} (hxa : x₁ < a) (hab : a < b) (hbx : b < x₂)
    (hy1 : y₁ < 0) (hy2 : 0 < y₂)
    (B : Finset ι) (β ℓ intH_μ intH_ν : ι → ℝ) (Z : ι → Finset ℂ)
    (hβ_pos : ∀ i ∈ B, 0 < β i)
    (m : ℝ) (hm_nonneg : 0 ≤ m)
    (μ_lim : MeasureTheory.Measure ℂ) [MeasureTheory.IsFiniteMeasure μ_lim]
    (hμ_pos : 0 < μ_lim (Lemma61CauchyPompeiu.openRectSet x₁ x₂ y₁ y₂))
    (ρ_seq : ℕ → MeasureTheory.Measure ℂ) [∀ k, MeasureTheory.SFinite (ρ_seq k)]
    {M : ℝ} (hM : 0 ≤ M)
    (hρ_seq_mass : ∀ k, ρ_seq k Set.univ ≤ ENNReal.ofReal M)
    (F : ℝ → ℝ) (F' : ℂ → ℂ)
    (C_ρ_seq : ℕ → ℂ → ℂ) (C_h_ρ : ℝ → ℂ → ℂ) (C_h_ρ_seq : ℝ → ℕ → ℂ → ℂ)
    (hF_cont_Icc : ContinuousOn F (Set.Icc a b))
    (hF_deriv_Ioo : ∀ x ∈ Set.Ioo a b, HasDerivAt F (F' (x : ℂ)).re x)
    (hF'_diff : ∀ x ∈ Set.Icc x₁ x₂, ∀ y ∈ Set.Icc y₁ y₂,
      DifferentiableAt ℂ F' ((x : ℂ) + (y : ℂ) * Complex.I))
    (hF'_cont : ContinuousOn (fun p : ℝ × ℝ => F' ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I))
      (Set.Icc x₁ x₂ ×ˢ Set.Icc y₁ y₂))
    (hF''_cont : ContinuousOn (fun p : ℝ × ℝ => deriv F' ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I))
      (Set.Icc x₁ x₂ ×ˢ Set.Icc y₁ y₂))
    (hmeas_F : Measurable F')
    (hmeas_C : Measurable (fun z : ℂ => ∫ w : ℂ, (z - w)⁻¹ ∂(ENNReal.ofReal m • μ_lim +
      ∑ i ∈ B, ENNReal.ofReal (β i) • ∑ ζ ∈ Z i, MeasureTheory.Measure.dirac ζ)))
    (hmeas_seq : ∀ k, Measurable (C_ρ_seq k))
    (hmeas_chi : ∀ h, Measurable (C_h_ρ h))
    (hmeas_chi_seq : ∀ h k, Measurable (C_h_ρ_seq h k))
    (hpt_ρ : ∀ h > 0, ∀ᵐ z ∂((MeasureTheory.volume : MeasureTheory.Measure ℂ).restrict
        (Lemma61CauchyPompeiu.rectSet x₁ x₂ y₁ y₂)),
      ENNReal.ofReal ‖(∫ w : ℂ, (z - w)⁻¹ ∂(ENNReal.ofReal m • μ_lim +
        ∑ i ∈ B, ENNReal.ofReal (β i) • ∑ ζ ∈ Z i, MeasureTheory.Measure.dirac ζ)) - C_h_ρ h z‖ ≤
      ∫⁻ w : ℂ, ENNReal.ofReal ‖HolomorphicObstruction.chi h (z - w) - (z - w)⁻¹‖
        ∂(ENNReal.ofReal m • μ_lim + ∑ i ∈ B, ENNReal.ofReal (β i) • ∑ ζ ∈ Z i, MeasureTheory.Measure.dirac ζ))
    (hpt_seq : ∀ h > 0, ∀ k, ∀ᵐ z ∂((MeasureTheory.volume : MeasureTheory.Measure ℂ).restrict
        (Lemma61CauchyPompeiu.rectSet x₁ x₂ y₁ y₂)),
      ENNReal.ofReal ‖C_ρ_seq k z - C_h_ρ_seq h k z‖ ≤
      ∫⁻ w : ℂ, ENNReal.ofReal ‖HolomorphicObstruction.chi h (z - w) - (z - w)⁻¹‖ ∂(ρ_seq k))
    (hchi_conv : ∀ h > 0, ∀ ε > 0, ∃ N : ℕ, ∀ k ≥ N,
      ∫⁻ z in Lemma61CauchyPompeiu.rectSet x₁ x₂ y₁ y₂,
        ENNReal.ofReal ‖C_h_ρ_seq h k z - C_h_ρ h z‖ ∂(MeasureTheory.volume : MeasureTheory.Measure ℂ) ≤
        ENNReal.ofReal ε)
    (hF_conv : ∀ ε > 0, ∃ N : ℕ, ∀ k ≥ N,
      ∫⁻ z in Lemma61CauchyPompeiu.rectSet x₁ x₂ y₁ y₂,
        ENNReal.ofReal ‖F' z - C_ρ_seq k z‖ ∂(MeasureTheory.volume : MeasureTheory.Measure ℂ) ≤
        ENNReal.ofReal ε)
    (hInt_μ : ∀ c : ℝ,
      (∀ x ∈ Set.Icc a b,
        F x = c + ∑ i ∈ B, β i * (ℓ i + ∑ ζ ∈ Z i, Real.log ‖(x : ℂ) - ζ‖)) →
      lam = c + ∑ i ∈ B, β i * intH_μ i)
    (hZero_μ : ∀ i ∈ B, intH_μ i = 0)
    (hInt_ν :
      (∀ x ∈ Set.Icc a b,
        F x = lam + ∑ i ∈ B, β i * (ℓ i + ∑ ζ ∈ Z i, Real.log ‖(x : ℂ) - ζ‖)) →
      intF_ν = lam + ∑ i ∈ B, β i * intH_ν i)
    (hAdmiss_ν : ∀ i ∈ B, 0 ≤ intH_ν i) :
    let ρ : MeasureTheory.Measure ℂ :=
      ENNReal.ofReal m • μ_lim + ∑ i ∈ B, ENNReal.ofReal (β i) • ∑ ζ ∈ Z i, MeasureTheory.Measure.dirac ζ
    ρ (Lemma61CauchyPompeiu.openRectSet x₁ x₂ y₁ y₂) = 0 ∧
    m = 0 ∧
    (∀ i ∈ B, ∀ ζ ∈ Z i, ζ ∉ Lemma61CauchyPompeiu.openRectSet x₁ x₂ y₁ y₂) ∧
    (∀ x ∈ Set.Ioo a b, (F' (x : ℂ)).re = ∑ i ∈ B, β i * ∑ ζ ∈ Z i, (((x : ℂ) - ζ)⁻¹).re) ∧
    (∀ x ∈ Set.Icc a b,
      F x = lam + ∑ i ∈ B, β i * (ℓ i + ∑ ζ ∈ Z i, Real.log ‖(x : ℂ) - ζ‖)) ∧
    (lam ≤ intF_ν ∧ (intF_ν = lam ↔ ∀ i ∈ B, intH_ν i = 0)) :=
  Paper5Chain.chain_lemma_6_1_full_exposed_face hxa hab hbx hy1 hy2 B β ℓ intH_μ intH_ν Z
    hβ_pos m hm_nonneg μ_lim hμ_pos ρ_seq hM hρ_seq_mass F F' C_ρ_seq C_h_ρ C_h_ρ_seq
    hF_cont_Icc hF_deriv_Ioo hF'_diff hF'_cont hF''_cont hmeas_F hmeas_C hmeas_seq hmeas_chi
    hmeas_chi_seq hpt_ρ hpt_seq hchi_conv hF_conv hInt_μ hZero_μ hInt_ν hAdmiss_ν

#print axioms bridge_lemma_6_1_full_exposed_face

end Paper5Complete
