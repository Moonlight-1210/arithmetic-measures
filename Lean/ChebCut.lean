import ChebEnergy
import ChebFactors
import TraceBridge

/-!
Truncated logarithmic certificates for a probability on a compact interval.
Retaining a family B costs the degree correction H times the mass of the
deleted family. No atomlessness or energy estimate is used here.
-/
noncomputable section
open MeasureTheory Real Filter TraceRoots TraceMajorant
open TraceBridge
open scoped Classical
namespace ChebCut

variable {A B : Finset P} {a : P → ℝ} {F : ℝ → ℝ} {μ : Measure ℝ}
    {b x y C H e r s : ℝ}

private lemma integrable_on_interval [IsProbabilityMeasure μ]
    (hF : Continuous F) (hK : ∀ᵐ z ∂μ, z ∈ Set.Icc x y) : Integrable F μ := by
  have hi : IntegrableOn F (Set.Icc x y) μ :=
    hF.continuousOn.integrableOn_compact isCompact_Icc
  rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem hK] at hi

lemma cut_integrable [IsProbabilityMeasure μ] (hK : ∀ᵐ z ∂μ, z ∈ Set.Icc x y)
    (p : P) (hr : 0 < r) : Integrable (fun z : ℝ => truncated p z r) μ := by
  apply integrable_on_interval _ hK
  unfold truncated
  apply continuous_const.add
  exact continuous_finsetSum _ fun w _ => by fun_prop (disch := intro; positivity)

lemma field_bound (ht : ChebEnergy.Tests μ H) (hn : ∀ p ∈ A, p ≠ 0)
    (ha : ∀ p ∈ A, 0 < a p) (hb : B ⊆ A) :
    Integrable (ChebFactors.field B a) μ ∧
    -H * mass B a ≤ ∫ z, ChebFactors.field B a z ∂μ := by
  let f (p : P) (z : ℝ) := a p * log ‖Polynomial.aeval (z:ℂ) p‖
  have hf (p : P) (hp : p ∈ B) : Integrable (f p) μ :=
    ((ht.2.1 p (hn p (hb hp))).1).const_mul (a p)
  refine ⟨integrable_finsetSum B hf, ?_⟩
  change -H * mass B a ≤ ∫ z, ∑ p ∈ B, f p z ∂μ
  rw [integral_finsetSum B hf, mass, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro p hp
  unfold f
  rw [integral_const_mul, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (ht.2.1 p (hn p (hb hp))).2 (ha p (hb hp)).le

/-- Average error for the retained field, with the deleted degree correction. -/
lemma gap_bound (hF : Continuous F) (hK : ∀ᵐ z ∂μ, z ∈ Set.Icc x y)
    (ht : ChebEnergy.Tests μ H) (hn : ∀ p ∈ A, p ≠ 0)
    (ha : ∀ p ∈ A, 0 < a p) (hm : mass A a = 1)
    (hnear : (∫ z, F z ∂μ) - b + H ≤ e) (hb : B ⊆ A) :
    Integrable (fun z => (-b + H * mass (A \ B) a) + F z - ChebFactors.field B a z) μ ∧
    (∫ z, (-b + H * mass (A \ B) a) + F z - ChebFactors.field B a z ∂μ) ≤ e := by
  have := ht.1
  obtain ⟨hi, hl⟩ := field_bound ht hn ha hb
  have hfi := integrable_on_interval hF hK
  have hj : Integrable (fun z => (-b + H * mass (A \ B) a) + F z) μ :=
    (integrable_const _).add hfi
  refine ⟨hj.sub hi, ?_⟩
  rw [integral_sub hj hi, integral_add (integrable_const _) hfi, integral_const,
    probReal_univ, one_smul]
  have hm' : mass (A \ B) a + mass B a = 1 := (Finset.sum_sdiff hb).trans hm
  linarith [congrArg (fun u => H * u) hm']

/-- The regular field of B can be subtracted from the full truncation at
almost every point, since each test excludes its own exceptional roots. -/
lemma partial_cut (hK : ∀ᵐ z ∂μ, z ∈ Set.Icc x y) (ht : ChebEnergy.Tests μ H)
    (hn : ∀ p ∈ A, p ≠ 0) (hs : ∀ p ∈ A, (p.aroots ℂ).Nodup)
    (ha : ∀ p ∈ A, 0 < a p)
    (hcut : ∀ z ∈ Set.Icc x y, ∀ t : ℝ, 0 < t → t ≤ 1 →
      ∑ p ∈ A, a p * truncated p z t ≤ F z - b + C*t)
    (hb : B ⊆ A) (hr : 0 < r) (hr1 : r ≤ 1) :
    ∀ᵐ z : ℝ ∂μ, (∑ p ∈ A \ B, a p * truncated p z r) + H * mass (A \ B) a ≤
      (-b + H * mass (A \ B) a) + F z - ChebFactors.field B a z + C*r := by
  have hreg : ∀ᵐ z : ℝ ∂μ, regular B z :=
    (ae_ball_iff B.countable_toSet).mpr fun p hp => ht.2.2 p (hn p (hb hp))
  filter_upwards [hK, hreg] with z hz hroot
  have hu := hcut z hz r hr hr1
  rw [← Finset.sum_sdiff hb] at hu
  have hl : ChebFactors.field B a z ≤ ∑ p ∈ B, a p * truncated p z r := by
    apply Finset.sum_le_sum
    intro p hp
    have hl' := regularValue_le p (hn p (hb hp)) (hs p (hb hp)) z r hr
    rw [regularValue, if_neg (hroot p hp)] at hl'
    exact mul_le_mul_of_nonneg_left hl' (ha p (hb hp)).le
  linarith

/-- A truncated contribution for any subfamily, inclusive of its degree cost. -/
theorem mixed_le (hF : Continuous F) (hK : ∀ᵐ z ∂μ, z ∈ Set.Icc x y)
    (ht : ChebEnergy.Tests μ H) (hn : ∀ p ∈ A, p ≠ 0)
    (hs : ∀ p ∈ A, (p.aroots ℂ).Nodup) (ha : ∀ p ∈ A, 0 < a p)
    (hm : mass A a = 1) (hnear : (∫ z, F z ∂μ) - b + H ≤ e)
    (hcut : ∀ z ∈ Set.Icc x y, ∀ t : ℝ, 0 < t → t ≤ 1 →
      ∑ p ∈ A, a p * truncated p z t ≤ F z - b + C*t)
    (hb : B ⊆ A) (hr : 0 < r) (hr1 : r ≤ 1) :
    mixed μ B a (fun _ => r) + H * mass B a ≤ e + C*r := by
  have := ht.1
  have hsub : A \ B ⊆ A := Finset.sdiff_subset
  obtain ⟨hg, hu⟩ := gap_bound hF hK ht hn ha hm hnear hsub
  have hp := partial_cut hK ht hn hs ha hcut hsub hr hr1
  rw [Finset.sdiff_sdiff_eq_self hb] at hg hu hp
  let f (p : P) (z : ℝ) := a p * truncated p z r
  have hf (p : P) (_hp : p ∈ B) : Integrable (f p) μ :=
    (cut_integrable hK p hr).const_mul (a p)
  have hi := integrable_finsetSum B hf
  have h := integral_mono_ae (hi.add (integrable_const (H * mass B a)))
    (hg.add (integrable_const (C*r))) hp
  simp only [Pi.add_apply] at h
  rw [integral_add hi (integrable_const _), integral_add hg (integrable_const _),
    integral_const, integral_const, probReal_univ, one_smul, one_smul,
    integral_finsetSum B hf] at h
  unfold f at h
  simp_rw [integral_const_mul] at h
  exact h.trans (add_le_add hu le_rfl)

lemma cut_lower (hn : ∀ p ∈ A, p ≠ 0) (hs : ∀ p ∈ A, (p.aroots ℂ).Nodup)
    (ha : ∀ p ∈ A, 0 < a p) (hb : B ⊆ A) (z : ℝ) (hr : 0 < r) :
    mass B a * (2*log r) ≤ ∑ p ∈ B, a p * truncated p z r := by
  unfold mass
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro p hp
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (ha p (hb hp)).le
  have h := Finset.sum_le_sum (s := rootsOf p) (fun w _ =>
    Real.log_le_log (show 0 < r^2 by positivity) (le_max_left _ ‖(z:ℂ)-w‖))
  rw [Finset.sum_const, nsmul_eq_mul, count_roots (hs p (hb hp)), Real.log_pow] at h
  norm_num at h
  exact h.trans (le_add_of_nonneg_left (TraceArcsine.lead_nonneg (hn p (hb hp))))

/-- Error in approximating the external field by the retained ordinary logarithms. -/
theorem tail_L1 (hF : Continuous F) (hK : ∀ᵐ z ∂μ, z ∈ Set.Icc x y)
    (ht : ChebEnergy.Tests μ H) (hn : ∀ p ∈ A, p ≠ 0)
    (hs : ∀ p ∈ A, (p.aroots ℂ).Nodup) (ha : ∀ p ∈ A, 0 < a p)
    (hm : mass A a = 1) (hnear : (∫ z, F z ∂μ) - b + H ≤ e)
    (hcut : ∀ z ∈ Set.Icc x y, ∀ t : ℝ, 0 < t → t ≤ 1 →
      ∑ p ∈ A, a p * truncated p z t ≤ F z - b + C*t)
    (hC : 0 ≤ C) (hH : 0 ≤ H) (hb : B ⊆ A) (hs₀ : 0 ≤ s) :
    (∫ z, |ChebFactors.field B a z - ((-b + H * mass (A \ B) a) + F z)| ∂μ) ≤
      e + 2*C*exp (-s) + 4*s*mass (A \ B) a := by
  have := ht.1
  obtain ⟨hg, hu⟩ := gap_bound hF hK ht hn ha hm hnear hb
  have hp := partial_cut hK ht hn hs ha hcut hb (exp_pos (-s))
    (exp_le_one_iff.mpr (neg_nonpos.mpr hs₀))
  have hsub : A \ B ⊆ A := Finset.sdiff_subset
  have hnn : 0 ≤ mass (A \ B) a := Finset.sum_nonneg fun p h =>
    mul_nonneg (ha p (hsub h)).le (Nat.cast_nonneg _)
  let d := 2*C*exp (-s) + 4*s*mass (A \ B) a
  have hd : 0 ≤ d := by unfold d; positivity
  have h := integral_mono_ae hg.abs (hg.add (integrable_const d)) (by
    filter_upwards [hp] with z hz
    have hl := cut_lower hn hs ha hsub z (exp_pos (-s))
    rw [Real.log_exp] at hl
    simp only [Pi.add_apply]
    apply abs_le.mpr
    unfold d at *
    constructor <;> linarith [mul_nonneg hH hnn])
  simp only [Pi.add_apply] at h
  rw [integral_add hg (integrable_const d), integral_const, probReal_univ, one_smul] at h
  simp_rw [abs_sub_comm (ChebFactors.field B a _)]
  unfold d at h
  linarith

#print axioms ChebCut.mixed_le
#print axioms ChebCut.tail_L1
end ChebCut

