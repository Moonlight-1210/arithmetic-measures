import SweepLimit
import SweepDiagonal

/-! Every orbit below the weighted threshold forces its own factor
into near-optimal certificates. A simultaneous penalty also sees
all the roots off the interval in the entire certificate. -/
noncomputable section
open Real MeasureTheory Filter TraceRoots TraceNormalize ChebUnit ChebStability
open SweepBase SweepHeight SweepLimit SweepTests ChebExceptional
open scoped Classical Topology
namespace SweepForced

def drift (B : Block) := ∑ p ∈ B.s, B.w p * ∑ w ∈ rootsOf p, defect w

lemma drift_nonneg (B : Block) : 0 ≤ drift B :=
  Finset.sum_nonneg fun p _ => mul_nonneg (B.nonneg p)
    (Finset.sum_nonneg fun w _ => defect_nonneg w)

variable {F : ℂ → ℂ} {R : P} {b C t : ℝ} {B : Block}

theorem forced (hF : Differentiable ℂ F) (hB : ListAt F C b B)
    (hR : Factor R) (ht : 0 < t) (ht1 : t ≤ 1) :
    b - score F R - C*t + loss R * drift B / 8 ≤
      (2*log (1/t) - (log |(R.discr:ℝ)| + 2*logLead R)/R.natDegree) * B.w R := by
  let ρ : Measure ℝ := law R hR
  have hρ : IsProbabilityMeasure ρ := inferInstanceAs
    (IsProbabilityMeasure (law R hR : Measure ℝ))
  let k := (log |(R.discr:ℝ)| + 2*logLead R) / R.natDegree + 2*log t
  have hx (p : P) (hp : p ∈ B.s) :
      -H R * (B.w p * p.natDegree) +
        loss R * (B.w p * ∑ w ∈ rootsOf p, defect w) / 8 +
        (if R = p then k * B.w p else 0) ≤
      ∫ x : ℝ, B.w p * truncated p x t ∂ρ := by
    have h := mul_le_mul_of_nonneg_left
      (SweepDiagonal.bound hR (B.factor _ hp) ht).2 (B.nonneg p)
    rw [integral_const_mul]
    unfold k ρ
    split_ifs at h ⊢ <;> linarith
  have hi (p : P) (hp : p ∈ B.s) :
      Integrable (fun x : ℝ => B.w p * truncated p x t) ρ :=
    (SweepDiagonal.bound hR (B.factor _ hp) ht).1.const_mul _
  have hh := Finset.sum_le_sum hx
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_div,
    ← Finset.mul_sum,Finset.sum_ite_eq,← integral_finsetSum _ hi,
    ← TraceBridge.mass,hB.mass] at hh
  have he : (if R ∈ B.s then k * B.w R else 0) = k * B.w R := by
    split_ifs with e
    · rfl
    rw [B.outside R e,mul_zero]
  rw [he] at hh
  have hf := SweepMix.cont_int (supp hR) (continuous_field hF)
  have hl : (fun x : ℝ => ∑ p ∈ B.s, B.w p * truncated p x t) ≤ᵐ[ρ]
      (fun x => field F x - b + C*t) := by
    have ha : ∀ᵐ x ∂ρ, x ∈ I := mem_of_superset Measure.support_mem_ae (supp hR)
    exact ha.mono fun x hx => hB.cut t ht ht1 x hx
  have hu := hh.trans (integral_mono_ae (integrable_finsetSum _ hi)
    ((hf.sub (integrable_const b)).add (integrable_const (C*t))) hl)
  simp only [Pi.add_apply,Pi.sub_apply] at hu
  rw [integral_add (by exact hf.sub (integrable_const b)) (integrable_const _),
    integral_sub hf (integrable_const _),integral_const,integral_const,probReal_univ,
    one_smul,one_smul] at hu
  rw [one_div,log_inv]
  change b - ((∫ x, field F x ∂ρ) + H R) - C*t + _ ≤ _
  unfold k at hu
  unfold drift
  linarith

theorem basic (hF : Differentiable ℂ F) (hB : ListAt F C b B)
    (hR : Factor R) (ht : 0 < t) (ht1 : t ≤ 1) :
    b - score F R - C*t ≤
      (2*log (1/t) - (log |(R.discr:ℝ)| + 2*logLead R)/R.natDegree) * B.w R :=
  (le_add_of_nonneg_right (div_nonneg (mul_nonneg (loss_nonneg R)
    (drift_nonneg B)) (by norm_num))).trans (forced hF hB hR ht ht1)

#print axioms forced
#print axioms basic
end SweepForced
