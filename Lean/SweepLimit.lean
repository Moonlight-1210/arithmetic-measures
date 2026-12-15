import SweepPair
import SweepWeak
import SweepMetric
import SweepConjugates

/-! Global weighted equidistribution. No restrictions on the complex
roots enter the finite hypothesis. The target value is the interval
integer Chebyshev threshold. Existence of an algebraic sequence realizing
that value is separate from this assertion. -/
noncomputable section
open Real MeasureTheory Filter TraceRoots TraceNormalize ChebUnit ChebStability
open SweepTests SweepHeight SweepBase SweepConjugates
open scoped Classical Topology
namespace SweepLimit

def score (F : ℂ → ℂ) (R : P) := objective F (SweepMix.mix R SweepDisk.β) (H R)

variable {F : ℂ → ℂ} {R S : ℕ → P} {μ : ProbabilityMeasure ℝ} {J b : ℝ}

/-- One certificate controls every orbit except its factors. -/
theorem certificate (hF : Differentiable ℂ F) (hb : b < value F) :
    ∃ p : P, p ≠ 0 ∧ 0 < p.natDegree ∧ ∀ q : P, Factor q → ¬q ∣ p →
      b + loss q * total p / 8 / p.natDegree ≤ score F q := by
  obtain ⟨p,hp,hd,hu⟩ := below hF hb
  refine ⟨p,hp,hd,?_⟩
  intro q hq hnd
  let ρ : Measure ℝ := law q hq
  have ha : ∀ᵐ x ∂ρ, x ∈ I := mem_of_superset Measure.support_mem_ae (supp hq)
  obtain ⟨hn,hi,hl⟩ := test hq hp hnd
  have hf := SweepMix.cont_int (supp hq) (continuous_field hF)
  have hle : (fun x : ℝ => log ‖Polynomial.aeval (x:ℂ) p‖) ≤ᵐ[ρ]
      (fun x => (field F x - b) * p.natDegree) := by
    filter_upwards [ha,hn] with x hx hx'
    exact (log_le_iff_le_exp (norm_pos_iff.mpr hx')).mpr (hu x hx)
  have hv := hl.trans (integral_mono_ae hi ((hf.sub (integrable_const b)).mul_const
    (p.natDegree:ℝ)) hle)
  simp only [Pi.sub_apply] at hv
  rw [integral_mul_const,integral_sub hf (integrable_const _),integral_const,
    probReal_univ,one_smul] at hv
  change _ ≤ (∫ x, field F x ∂(law q hq : Measure ℝ)) + H q
  have hd' : 0 < (p.natDegree:ℝ) := Nat.cast_pos.mpr hd
  field_simp
  linarith

theorem eventual (hF : Differentiable ℂ F) (hr : ∀ n, Factor (R n))
    (hinj : Function.Injective R) (hb : b < value F) :
    ∀ᶠ n in atTop, b ≤ score F (R n) := by
  obtain ⟨p,hp,_,h⟩ := certificate hF hb
  filter_upwards [ChebEmpirical.eventually_not_dvd hr hinj hp] with n hn
  exact (le_add_of_nonneg_right (div_nonneg (div_nonneg
    (mul_nonneg (loss_nonneg _) (total_nonneg _)) (by norm_num)) (by positivity))).trans
      (h _ (hr n) hn)

/-- Both arrays may coincide or intersect arbitrarily often. -/
theorem joint (hF : Differentiable ℂ F) (hμ : Attains F (μ : Measure ℝ) J)
    (hr : ∀ n, Factor (R n)) (hir : Function.Injective R)
    (ht : Tendsto (fun n => score F (R n)) atTop (𝓝 (value F)))
    (hs : ∀ n, Factor (S n)) (his : Function.Injective S)
    (hu : Tendsto (fun n => score F (S n)) atTop (𝓝 (value F))) :
    Tendsto (fun n => pairCost (R n) (S n) + loss (R n) * loss (S n) / 8)
      atTop (𝓝 0) := by
  obtain ⟨hw,hh,_⟩ := convergence hF hμ (rows hr hir) ht
  obtain ⟨hx,hk,_⟩ := convergence hF hμ (rows hs his) hu
  have hd := degree hr hir hh
  refine tendsto_order.mpr ⟨fun b hb => Eventually.of_forall (fun n =>
    hb.trans_le (add_nonneg (pair_nonneg (hr n) (hs n))
      (div_nonneg (mul_nonneg (loss_nonneg _) (loss_nonneg _)) (by norm_num)))),?_⟩
  intro b hb
  obtain ⟨N,hN⟩ := ((SweepWeak.limit hF hμ).eventually (gt_mem_nhds
    (show -2*J < b-2*J by linarith))).exists
  have hn := SweepWeak.weak (fun n => supp (hr n)) (fun n => supp (hs n))
    hμ.1.1 hμ.1.1 hw hx N
  have hb' : (∫ p, SweepDouble.clip N p ∂(μ : Measure ℝ).prod (μ : Measure ℝ)) +
      J + J + 0 < b := by linarith
  have hv := (((hn.add hh).add hk).add ((tendsto_const_nhds (x:=(N:ℝ))).div_atTop hd))
  filter_upwards [hv.eventually (gt_mem_nhds hb')] with n h
  refine (SweepPair.finite (hr n) (hs n) N).trans_lt (lt_of_le_of_lt ?_ h)
  exact add_le_add le_rfl (by split_ifs <;> first | exact le_rfl | positivity)

theorem defects (hF : Differentiable ℂ F) (hμ : Attains F (μ : Measure ℝ) J)
    (hr : ∀ n, Factor (R n)) (hir : Function.Injective R)
    (ht : Tendsto (fun n => score F (R n)) atTop (𝓝 (value F))) :
    Tendsto (fun n => loss (R n)) atTop (𝓝 0) := by
  have hv := joint hF hμ hr hir ht hr hir ht
  refine tendsto_order.mpr ⟨fun b hb => Eventually.of_forall
    (fun n => hb.trans_le (loss_nonneg _)),?_⟩
  intro b hb
  filter_upwards [hv.eventually (gt_mem_nhds (show 0 < b*b/8 by positivity))] with n hn
  nlinarith [pair_nonneg (hr n) (hr n)]

theorem discriminants (hF : Differentiable ℂ F) (hr : ∀ n, Factor (R n))
    (hir : Function.Injective R)
    (ht : Tendsto (fun n => score F (R n)) atTop (𝓝 (value F))) :
    Tendsto (fun n => log |((R n).discr:ℝ)| / ((R n).natDegree:ℝ)^2)
      atTop (𝓝 0) := by
  obtain ⟨μ,J,hμ⟩ := attaining_probability hF
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (joint hF hμ hr hir ht hr hir ht) (fun n => (ChebPair.discr (hr n)).1) ?_
  intro n
  unfold pairCost height
  linarith [(ChebPair.discr (hr n)).2, mul_self_nonneg (loss (R n))]

theorem resultants (hF : Differentiable ℂ F)
    (hr : ∀ n, Factor (R n)) (hir : Function.Injective R)
    (ht : Tendsto (fun n => score F (R n)) atTop (𝓝 (value F)))
    (hs : ∀ n, Factor (S n)) (his : Function.Injective S)
    (hu : Tendsto (fun n => score F (S n)) atTop (𝓝 (value F)))
    (hne : ∀ᶠ n in atTop, R n ≠ S n) :
    Tendsto (fun n => log |((Polynomial.resultant (R n) (S n) (R n).natDegree
        (S n).natDegree : ℤ) : ℝ)| / (((R n).natDegree:ℝ) * (S n).natDegree))
      atTop (𝓝 0) := by
  obtain ⟨μ,J,hμ⟩ := attaining_probability hF
  have hv : Tendsto (fun n => pairCost (R n) (S n)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (joint hF hμ hr hir ht hs his hu) (fun n => pair_nonneg (hr n) (hs n))
      (fun n => le_add_of_nonneg_right (div_nonneg
        (mul_nonneg (loss_nonneg _) (loss_nonneg _)) (by norm_num)))
  exact hv.congr' (hne.mono fun n hn => (ChebPair.resultant (hr n) (hs n) hn).2.symm)

theorem global_orbits (hF : Differentiable ℂ F) :
    ∃ (μ : ProbabilityMeasure ℝ) (J : ℝ), Attains F (μ : Measure ℝ) J ∧
    ∀ (R : ℕ → P) (hr : ∀ n, Factor (R n)), Function.Injective R →
      Tendsto (fun n => score F (R n)) atTop (𝓝 (value F)) →
      Tendsto (fun n => orbit (R n) (hr n)) atTop (𝓝 (lift μ)) ∧
      Tendsto (fun n => H (R n)) atTop (𝓝 J) ∧
      Tendsto (fun n => SweepMetric.W (R n)) atTop (𝓝 J) ∧
      Tendsto (fun n => loss (R n)) atTop (𝓝 0) ∧
      Tendsto (fun n => log |((R n).discr:ℝ)| / ((R n).natDegree:ℝ)^2)
        atTop (𝓝 0) := by
  obtain ⟨μ,J,hμ⟩ := attaining_probability hF
  refine ⟨μ,J,hμ,?_⟩
  intro R hr hir ht
  obtain ⟨hw,hh,_⟩ := convergence hF hμ (rows hr hir) ht
  have hd := defects hF hμ hr hir ht
  exact ⟨transfer hr hd hw,hh,SweepMetric.weil_limit hh hd,hd,discriminants hF hr hir ht⟩

#print axioms certificate
#print axioms eventual
#print axioms joint
#print axioms defects
#print axioms discriminants
#print axioms resultants
#print axioms global_orbits
end SweepLimit
