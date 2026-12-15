import TraceLocal

/-! The unnormalized finite dual problem has a finite supremum.
No primal measure, compactness, or energy theorem is assumed here. -/

noncomputable section
open Real MeasureTheory TraceRoots TraceMajorant TraceArcsine TraceConsequences TraceRate
open scoped Classical
namespace TraceNormalize

variable {b c L : ℝ}

lemma SmithDual.mono (h : SmithDual b) (hc : c ≤ b) : SmithDual c := by
  obtain ⟨n,Q,w,hn,hp,he⟩ := h
  refine ⟨n,Q,w,hn,hp,fun x hx hr => ?_⟩
  exact (add_le_add_left hc _).trans (he x hx hr)

lemma SmithDual.le_eight (h : SmithDual b) : b ≤ 8 := by
  rcases le_total b 0 with h₀ | h₀
  · exact h₀.trans (by norm_num)
  obtain ⟨A,u,ho,_⟩ := h.to_ordinary h₀
  apply le_trans _ (budget ho)
  apply le_add_of_nonneg_right
  refine Finset.sum_nonneg fun p hp => mul_nonneg (ho.nonneg p hp)
    (add_nonneg (lead_nonneg (ho.nonzero p hp)) ?_)
  refine Finset.sum_nonneg fun z _ => ?_
  exact add_nonneg (add_nonneg (log_nonneg (by norm_num)) posLog_nonneg) posLog_nonneg

/-- The optimal value for Smith's original unnormalized finite inequalities. -/
def dualValue : ℝ := sSup {b : ℝ | SmithDual b}

theorem dual_sup : SmithSup dualValue :=
  isLUB_csSup ⟨1,SmithDual.one⟩ ⟨8,fun _ hb => SmithDual.le_eight hb⟩

lemma dual_one : 1 ≤ dualValue := dual_sup.one_le

lemma dual_eight : dualValue ≤ 8 :=
  dual_sup.2 (show 8 ∈ upperBounds {b | SmithDual b} from fun _ hb => SmithDual.le_eight hb)

theorem SmithDual.le_value (h : SmithDual b) : b ≤ dualValue := dual_sup.1 h

theorem below_dual (hb : b < dualValue) : SmithDual b := by
  obtain ⟨c,hc,_,hbc⟩ := dual_sup.near hb
  exact hc.mono hbc

theorem SmithSup.eq_value (h : SmithSup L) : L = dualValue :=
  IsLUB.unique h dual_sup

theorem weak_dual {μ : Measure ℝ} (hm : admissible μ) : dualValue ≤ mean μ :=
  optimality dual_sup.sharp hm

theorem SmithDual.weak_dual (h : SmithDual b) {μ : Measure ℝ} (hm : admissible μ) :
    b ≤ mean μ := h.le_value.trans (TraceNormalize.weak_dual hm)

theorem unique_at_dual (smith : SmithBound)
    (hex : ∃ η : Measure ℝ, admissible η ∧ mean η ≤ dualValue) :
    ∃ η : Measure ℝ, admissible η ∧ mean η = dualValue ∧ TraceEmbedding.energy η = 0 ∧
      IsCompact η.support ∧ η.support ⊆ Set.Ioc 0 TraceTail.cutoff ∧
      ∀ σ : Measure ℝ, admissible σ →
        dualValue ≤ mean σ ∧ (mean σ = dualValue ↔ σ = η) :=
  dual_sup.unique_minimum smith hex

#print axioms dual_sup
#print axioms below_dual
#print axioms weak_dual
#print axioms unique_at_dual
end TraceNormalize
end
