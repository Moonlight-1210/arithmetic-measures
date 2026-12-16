import WeightedEnergy
import TraceEmbedding
import MasterCircle
import Paper5Chain

/-!
# Concrete `Measure ℝ` / `Measure ℂ` Instantiation of Proposition 3.1 (`MasterCircle`)

Directly wires the repository's existing concrete `MeasureTheory` logarithmic
energy framework (`LogMixture.weighted`, `TraceEmbedding.emb`,
`TraceEmbedding.emb_energy`) into `MasterCircle.circle_self_energy_bound` and
`MasterCircle.master_circle_inequality`, eliminating the abstract real-number
hypotheses `hdiff_nonneg`, `hdiff_expand`, and `hself` in favor of actual
`Measure ℝ` / `Measure ℂ` objects.
-/

namespace ConcreteMasterCircle

open MeasureTheory Real Finset
open scoped Classical

/-- Concrete `Measure ℝ` Proposition 3.1 (`prop:master`, equation (3.2)):
given a probability measure `μ : Measure ℝ` with `TraceGood.finiteLog μ` and
finite logarithmic moment on `ℂ` (`LogKernel.d`), and finite diffuse block
measures `f i : Measure ℂ` of masses `d i = (f i).real Set.univ` satisfying the
pairwise separation inequalities (1.1)–(1.2), directly derives
`M² * (TraceEmbedding.energy μ + 2 H) ≤ 2 M ∑ w_i intHr_i + ∑ w_i² d_i log(1 / r_i)`
by combining `LogMixture.weighted`, `TraceEmbedding.emb_energy`,
`MasterCircle.circle_self_energy_bound`, and `MasterCircle.master_circle_inequality`. -/
theorem concrete_master_circle_inequality {ι : Type*} [DecidableEq ι] (S : Finset ι)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass (TraceEmbedding.emb μ)]
    (hμ_tail : Integrable (fun x => Real.log (LogKernel.d x)) (TraceEmbedding.emb μ))
    (hμ_good : TraceGood.finiteLog μ)
    (w ℓ r intHr : ι → ℝ) (f : ι → Measure ℂ) {H : ℝ}
    (hw : ∀ i ∈ S, 0 ≤ w i)
    (hr : ∀ i ∈ S, 0 < r i)
    (hf : ∀ i ∈ S, IsFiniteMeasure (f i))
    (hd : ∀ i ∈ S, NullSingletonClass (f i))
    (ht : ∀ i ∈ S, Integrable (fun x => Real.log (LogKernel.d x)) (f i))
    (hm : ∀ i ∈ S, LogKernel.good (TraceEmbedding.emb μ) (f i))
    (hb : ∀ i ∈ S, ∀ j ∈ S, LogKernel.good (f i) (f j))
    -- Separation axioms (1.1)–(1.2) on the block circle energies `LogKernel.energy (f i) (f j)`:
    (hoff : ∀ i ∈ S, ∀ j ∈ S, i ≠ j →
      -((f j).real Set.univ * ℓ i + (f i).real Set.univ * ℓ j) ≤ LogKernel.energy (f i) (f j))
    (hdiag : ∀ i ∈ S,
      -2 * (f i).real Set.univ * ℓ i + (f i).real Set.univ * Real.log (r i) ≤
        LogKernel.energy (f i) (f i))
    -- Fubini identity `I(μ, σ) + B = ∑ w_i intHr_i - H M`:
    (hfubini :
      (∑ i ∈ S, w i * LogKernel.energy (TraceEmbedding.emb μ) (f i)) +
        (∑ j ∈ S, w j * ℓ j) =
      (∑ i ∈ S, w i * intHr i) - H * (∑ i ∈ S, w i * (f i).real Set.univ)) :
    let d : ι → ℝ := fun i => (f i).real Set.univ
    let M : ℝ := ∑ i ∈ S, w i * d i
    M ^ 2 * (TraceEmbedding.energy μ + 2 * H) ≤
      2 * M * (∑ i ∈ S, w i * intHr i) +
        ∑ i ∈ S, w i ^ 2 * d i * Real.log (1 / r i) := by
  intro d M
  have hM_nonneg : 0 ≤ M := Finset.sum_nonneg fun i hi =>
    mul_nonneg (hw i hi) measureReal_nonneg
  -- Step 1: Negative definiteness `-I(M μ - σ) ≥ 0` directly from `LogMixture.weighted`!
  have hweighted := LogMixture.weighted (TraceEmbedding.emb μ) hμ_tail
    (TraceEmbedding.emb_good hμ_good) hw hf hd ht hm hb (M := M) rfl
  rw [TraceEmbedding.emb_energy μ] at hweighted
  set I_cross := ∑ i ∈ S, w i * LogKernel.energy (TraceEmbedding.emb μ) (f i)
  set I_σ := ∑ i ∈ S, ∑ j ∈ S, w i * w j * LogKernel.energy (f i) (f j)
  set I_diff := 2 * M * I_cross - M ^ 2 * TraceEmbedding.energy μ - I_σ
  have hdiff_nonneg : 0 ≤ I_diff := by dsimp only [I_diff]; linarith
  -- Step 2: Circle self-energy bound (3.1) directly from `MasterCircle.circle_self_energy_bound`!
  have hself := MasterCircle.circle_self_energy_bound S w d ℓ r
    (fun i j => LogKernel.energy (f i) (f j)) hw hr hoff hdiag
  -- Step 3: Exact cancellation of `-2 H M²` via `MasterCircle.master_circle_inequality`!
  have hmaster := MasterCircle.master_circle_inequality S w d r intHr
    (M := M) (B := ∑ j ∈ S, w j * ℓ j) (H := H)
    (I_μ := TraceEmbedding.energy μ) (I_σ := I_σ) (I_cross := I_cross) (I_diff := I_diff)
    hM_nonneg hdiff_nonneg rfl hself hfubini
  linarith [hmaster.1, hmaster.2]

#print axioms concrete_master_circle_inequality

/-- Full end-to-end concrete `Measure ℝ` / `Measure ℂ` Theorem 4.2:
combines the original repository's `LogMixture.weighted` and `TraceEmbedding.emb_energy`
with `MasterCircle.circle_self_energy_bound` and `Paper5Chain.chain_theorem_4_2_raw_R1_R2`
(`Theorem42IntervalSplit` + `Theorem42` + `UnifiedEngine`) to prove the Theorem 4.2
shifted-energy upper bound on a concrete probability measure `μ : Measure ℝ` with
ZERO abstract energy interfaces (`hdiff_nonneg`, `hdiff_expand`, `hself`) and
ZERO intermediate engine assumptions (`hLower`, `hUpper`, `hstep2`, `hstep3a`). -/
theorem concrete_theorem_4_2_raw_R1_R2 {ι : Type*} [DecidableEq ι] (A : Finset ι)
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
    -- Concrete `Measure ℂ` regularity and separation (1.1)–(1.2) on the block measures `f_blk`:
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
    -- Fubini identity on `μ` and `f_blk` with weights `w_i = (log(1/r₀) + 2 t_i / β)⁻¹`:
    (hfubini :
      (∑ i ∈ A, (Real.log (1 / r₀) + 2 * Theorem42.tVal (a i) / β)⁻¹ *
          LogKernel.energy (TraceEmbedding.emb μ) (f_blk i)) +
        (∑ j ∈ A, (Real.log (1 / r₀) + 2 * Theorem42.tVal (a j) / β)⁻¹ * ℓ j) =
      (∑ i ∈ A, (Real.log (1 / r₀) + 2 * Theorem42.tVal (a i) / β)⁻¹ * intHr i) -
        H * (∑ i ∈ A, (Real.log (1 / r₀) + 2 * Theorem42.tVal (a i) / β)⁻¹ *
          (f_blk i).real Set.univ))
    -- (R1) on singletons `{i}` at `r_i = r₀ e^{-2 t_i / β}`:
    (hR1_single : ∀ i ∈ A,
      a i * intHr i ≤ deltaT + C₁ * (r₀ * Real.exp (-2 * Theorem42.tVal (a i) / β)) ^ β)
    -- Raw `GoodSubmeasure` potential bound & (R2) hypotheses at each dyadic scale `s_k = 2^k T`:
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
        (min (1 / (16 * C₂)) (1 / (32 * L * (C₂ + 1))) * (K : ℝ)) := by
  let w : ι → ℝ := fun i => (Real.log (1 / r₀) + 2 * Theorem42.tVal (a i) / β)⁻¹
  let d : ι → ℝ := fun i => (f_blk i).real Set.univ
  let r : ι → ℝ := fun i => r₀ * Real.exp (-2 * Theorem42.tVal (a i) / β)
  have hlog_ge1 : 1 ≤ Real.log (1 / r₀) := by
    have h1 : Real.exp 1 ≤ 1 / r₀ := by
      rw [le_div_iff₀ hr₀0]
      have := mul_le_mul_of_nonneg_left hr₀1 (le_of_lt (Real.exp_pos 1))
      rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero] at this
    have := Real.log_le_log (Real.exp_pos 1) h1
    rwa [Real.log_exp] at this
  have hw : ∀ i ∈ A, 0 ≤ w i := by
    intro i _
    have ht_nn : 0 ≤ Theorem42.tVal (a i) := le_max_left _ _
    have hpos : 0 < Real.log (1 / r₀) + 2 * Theorem42.tVal (a i) / β := by positivity
    exact inv_nonneg.mpr (le_of_lt hpos)
  have hr : ∀ i ∈ A, 0 < r i := fun i _ => mul_pos hr₀0 (Real.exp_pos _)
  have hd_nonneg : ∀ i ∈ A, 0 ≤ d i := fun i _ => measureReal_nonneg
  let M : ℝ := ∑ i ∈ A, w i * d i
  have hweighted := LogMixture.weighted (TraceEmbedding.emb μ) hμ_tail
    (TraceEmbedding.emb_good hμ_good) hw hf hd ht hm hb (M := M) rfl
  rw [TraceEmbedding.emb_energy μ] at hweighted
  set I_cross := ∑ i ∈ A, w i * LogKernel.energy (TraceEmbedding.emb μ) (f_blk i)
  set I_σ := ∑ i ∈ A, ∑ j ∈ A, w i * w j * LogKernel.energy (f_blk i) (f_blk j)
  set I_diff := 2 * M * I_cross - M ^ 2 * TraceEmbedding.energy μ - I_σ
  have hdiff_nonneg : 0 ≤ I_diff := by dsimp only [I_diff]; linarith
  have hself := MasterCircle.circle_self_energy_bound A w d ℓ r
    (fun i j => LogKernel.energy (f_blk i) (f_blk j)) hw hr hoff hdiag
  exact Paper5Chain.chain_theorem_4_2_raw_R1_R2 A τ a d intHr
    hK hT hT8 hr₀0 hr₀1 hβ hC₀ hC₁ hC₂ hL hdeltaT hE rfl ha_pos hd_nonneg hd_ge1
    ht_le hbudget hR1_single hdiff_nonneg rfl hself hfubini
    hτ_Icc hpot f g P hg_meas hfs_tail hR2_int hP_card hf_reg hT_large

#print axioms concrete_theorem_4_2_raw_R1_R2

end ConcreteMasterCircle
