import ChebLimit

/-!
Single normalized witnesses at every strictly subcritical level. Both the
pointwise bound and its circle averages retain the external field.
-/
noncomputable section
open Real Polynomial ChebUnit ChebStability
namespace ChebWitness

theorem approx {F : ℂ → ℂ} (hF : Differentiable ℂ F) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ b : ℝ, b < value F →
      ∃ B : TraceNormalize.Block, TraceBridge.mass B.s B.w = 1 ∧
        (∀ x ∈ I, TraceMajorant.regular B.s x → B.value x ≤ field F x - b) ∧
        (∀ t : ℝ, 0 < t → t ≤ 1 → ∀ x ∈ I,
          ∑ p ∈ B.s, B.w p * TraceRoots.truncated p x t ≤ field F x - b + C*t) := by
  obtain ⟨C,hC,he⟩ := extension hF
  refine ⟨C+1,by linarith,?_⟩
  intro b hb
  obtain ⟨p,hp,hdeg,hu⟩ := below hF hb
  obtain ⟨B,hm,hv⟩ := ChebBlock.normalized hp hdeg
  have hn := fun q hq => (B.factor q hq).irred.ne_zero
  have hs := fun q hq => (B.factor q hq).simple
  have hpos : (0 : ℝ) < p.natDegree := by exact_mod_cast hdeg
  have hbound (w : ℂ) (hr : TraceMajorant.regular B.s w) {y : ℝ}
      (ht : ‖aeval w p‖ ≤ exp (y*p.natDegree)) : B.value w ≤ y :=
    (hv w hr).2.trans ((div_le_iff₀ hpos).mpr
      ((log_le_iff_le_exp (norm_pos_iff.mpr (hv w hr).1)).mpr ht))
  refine ⟨B,hm,fun x hx hr => hbound x hr (hu x hx),?_⟩
  intro t ht ht' x hx
  refine ChebAverage.bound hn hs B.w ht ?_
  intro z hz hr
  exact (hbound z hr (he p b hu x hx t ht.le ht' z hz.le)).trans (by linarith)

#print axioms approx
end ChebWitness
