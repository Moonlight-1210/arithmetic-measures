import ChebEnergy

/-!
Uniform bounded potential on a positive part of an interval-supported probability
satisfying the height tests.  The bound does not depend on the measure.
-/

noncomputable section
open MeasureTheory Real Filter TraceCover TraceChain

namespace ChebGood

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {x y H M : ℝ}

def bound (x y M : ℝ) := 4 * (max 0 (log (y-x)) + 2*|M|) + 8

lemma bound_nonneg (x y M : ℝ) : 0 ≤ bound x y M := by
  unfold bound
  linarith [le_max_left (0:ℝ) (log (y-x)),abs_nonneg M]

lemma first (hxy : x < y) (hK : ∀ᵐ z ∂μ, z ∈ Set.Icc x y) :
    Integrable (fun z : ℝ => z) μ := by
  apply (integrable_const (μ:=μ) (|x| + (y-x))).mono' measurable_id.aestronglyMeasurable
  filter_upwards [hK] with z hz
  rw [Real.norm_eq_abs, id_eq]
  exact abs_le.mpr ⟨by linarith [hz.1,neg_le_abs x], by linarith [hz.2,le_abs_self x]⟩

/-- Adding back the loss leaves the positive part of the logarithmic kernel. -/
lemma estimate (hK : ∀ᵐ z ∂μ, z ∈ Set.Icc x y) (hi : TraceGood.finiteLog μ) :
    TraceEmbedding.energy μ + TraceGood.total μ ≤ max 0 (log (y-x)) := by
  have h₁ : Integrable (fun u : ℝ×ℝ => log |u.1-u.2|) (μ.prod μ) := hi
  have h₂ := TraceGood.integrable_loss hi
  have h₃ : Integrable (fun u : ℝ×ℝ => log |u.1-u.2| + loss (u.2-u.1)) (μ.prod μ) := h₁.add h₂
  have hp : ∀ᵐ u : ℝ×ℝ ∂μ.prod μ, u.1 ∈ Set.Icc x y ∧ u.2 ∈ Set.Icc x y := by
    rw [Measure.ae_prod_iff_ae_ae (show MeasurableSet
        {u : ℝ×ℝ | u.1 ∈ Set.Icc x y ∧ u.2 ∈ Set.Icc x y} from
      (measurable_fst measurableSet_Icc).inter (measurable_snd measurableSet_Icc))]
    exact hK.mono fun a ha => hK.mono fun b hb => ⟨ha,hb⟩
  have he : (fun u : ℝ×ℝ => log |u.1-u.2| + loss (u.2-u.1)) ≤ᵐ[μ.prod μ]
        (fun _ => max 0 (log (y-x))) := by
    filter_upwards [hp] with u hu
    have hb : |u.1-u.2| ≤ y-x := abs_le.mpr
      ⟨by linarith [hu.1.1,hu.2.2],by linarith [hu.1.2,hu.2.1]⟩
    have hl : log |u.1-u.2| ≤ max 0 (log (y-x)) := by
      rcases (abs_nonneg (u.1-u.2)).eq_or_lt with hz|hz
      · rw [←hz,Real.log_zero]
        exact le_max_left _ _
      exact (Real.log_le_log hz hb).trans (le_max_right _ _)
    rw [loss,abs_sub_comm u.2 u.1,add_max]
    exact max_le (by linarith) (by linarith [le_max_left (0:ℝ) (log (y-x))])
  have hh := integral_mono_ae h₃ (integrable_const _) he
  rw [integral_add h₁ h₂,integral_const,probReal_univ,one_smul] at hh
  exact hh

omit [IsProbabilityMeasure μ] in
lemma part_ae (hK : ∀ᵐ z ∂μ, z ∈ Set.Icc x y) :
    ∀ᵐ z ∂TraceGood.part μ, z ∈ Set.Icc x y := by
  have h := ae_iff.mp (ae_restrict_of_ae (s:=TraceGood.region μ) hK)
  rw [ae_iff,TraceGood.part,Measure.smul_apply,h,smul_zero]

theorem good (hxy : x < y) (hK : ∀ᵐ z ∂μ, z ∈ Set.Icc x y)
    (hH : 0 ≤ H) (hh : H ≤ M) (ht : ChebEnergy.Tests μ H) :
    NullSingletonClass μ ∧ TraceGood.finiteLog μ ∧ Integrable (fun x : ℝ => x) μ ∧
      0 ≤ TraceEmbedding.energy μ + 2*H ∧ IsProbabilityMeasure (TraceGood.part μ) ∧
      NullSingletonClass (TraceGood.part μ) ∧
      (∀ᵐ z ∂TraceGood.part μ, z ∈ Set.Icc x y) ∧
      TraceChain.GoodPart μ (TraceGood.part μ) (bound x y M) := by
  obtain ⟨hn,hi,he⟩ := ChebEnergy.log_energy_bound hH ht
  obtain ⟨hp,hd,hg⟩ := TraceGood.good hi
  have hb : TraceGood.K μ ≤ bound x y M := by
    unfold TraceGood.K TraceGood.level bound
    linarith [estimate hK hi,le_abs_self M]
  exact ⟨hn,hi,first hxy hK,by linarith,hp,hd,part_ae hK,
    ⟨fun z => ⟨(hg.bound z).1,(hg.bound z).2.trans hb⟩, hg.transfer⟩⟩

#print axioms bound_nonneg
#print axioms estimate
#print axioms good

end ChebGood
