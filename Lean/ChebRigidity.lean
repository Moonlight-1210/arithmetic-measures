import ChebUnit
import ChebQuadratic
import ChebTaylor

/-!
Uniqueness and the exact energy identity at the weighted integer
Chebyshev threshold on [0,1]. The external field is the real part
of any entire function. All degrees in the definition are actual degrees.
-/
noncomputable section
open Real MeasureTheory Filter TraceEmbedding TraceUniqueness ChebStability
open scoped Classical
namespace ChebUnit

variable {μ ν : Measure ℝ} {F : ℂ → ℂ} {H J : ℝ}

theorem extension (hF : Differentiable ℂ F) : ∃ C : ℝ, 0 ≤ C ∧ Extension F C := by
  obtain ⟨A,hA,ha⟩ := ChebTaylor.majorant hF
  refine ⟨100*A+2,by positivity,?_⟩
  intro p b h x hx t ht ht1 z hz
  obtain ⟨d,hd,hq⟩ := ha x hx
  obtain ⟨Q,hQ,hb,hu⟩ := ChebQuadratic.majorant (f:=field F) hA hx hd hq
  obtain ⟨u,hu₀,hu₁,rfl⟩ := ChebBernstein.preimage z
  apply (ChebTilt.weighted p h hQ hb hu₀ hu₁ ht hx hz).trans
  exact exp_le_exp.mpr (mul_le_mul_of_nonneg_right
    (by linarith [hu u hu₀ hu₁ t ht ht1 hz]) (Nat.cast_nonneg _))

theorem zero (hF : Differentiable ℂ F) (ht : Feasible μ H)
    (he : objective F μ H ≤ value F) : energy μ + 2*H = 0 := by
  obtain ⟨C,hC,h⟩ := extension hF
  obtain ⟨M,hw⟩ := sharp hF h
  exact ChebStability.vanishing zero_lt_one hF hw hC ht.ae ht.positive.le ht.2 he

lemma Feasible.midpoint (h : Feasible μ H) (g : Feasible ν J) :
    Feasible (mid μ ν) ((H+J)/2) :=
  ⟨ChebMidpoint.support isClosed_Icc h.1 g.1,ChebMidpoint.tests h.2 g.2⟩

lemma midpoint_objective (hF : Differentiable ℂ F) (h : Feasible μ H) (g : Feasible ν J) :
    objective F (mid μ ν) ((H+J)/2) = (objective F μ H + objective F ν J)/2 := by
  unfold objective
  rw [midpoint_int (h.integrable hF) (g.integrable hF)]
  ring

theorem unique (hF : Differentiable ℂ F) (h : Attains F μ H)
    (g : Attains F ν J) : μ = ν ∧ H = J := by
  have hm := h.1.midpoint g.1
  have hv := midpoint_objective hF h.1 g.1
  rw [h.2,g.2] at hv
  have hz := zero hF hm (by linarith)
  have he := (ChebMidpoint.pair zero_lt_one h.1.1 g.1.1 h.1.positive.le g.1.positive.le
    h.1.2 g.1.2).2.2.2 hz
  subst ν
  exact ⟨rfl,add_left_cancel (show (∫ x, field F x ∂μ) + H =
    (∫ x, field F x ∂μ) + J from h.2.trans g.2.symm)⟩

/-- A single pair simultaneously gives the exact optimal value, the
energy identity, and the complete equality case for all real probabilities
passing the degree-shifted tests and supported on the unit interval. -/
theorem rigidity (hF : Differentiable ℂ F) :
    ∃ (μ : Measure ℝ) (H : ℝ), Attains F μ H ∧ 0 < H ∧
      NullSingletonClass μ ∧ TraceGood.finiteLog μ ∧ energy μ = -2*H ∧
      ∀ (ν : Measure ℝ) (J : ℝ), Feasible ν J →
        value F ≤ objective F ν J ∧
        (objective F ν J = value F ↔ ν = μ ∧ J = H) := by
  obtain ⟨μ,H,h⟩ := (minimum hF).2
  have hpos := h.1.positive
  have := h.1.2.1
  obtain ⟨hd,hi,_⟩ := ChebEnergy.log_energy_bound hpos.le h.1.2
  refine ⟨μ,H,h,hpos,hd,hi,by linarith [zero hF h.1 h.2.le],?_⟩
  intro ν J hg
  refine ⟨lower hF hg,fun hu => unique hF ⟨hg,hu⟩ h,?_⟩
  rintro ⟨rfl,rfl⟩
  exact h.2

theorem value_zero : value (fun _ => 0) = ChebValue.value I := by
  unfold value ChebValue.value
  congr 1
  ext b
  rw [ChebMain.level_iff]
  simp only [ChebWeighted.normAt,field,Complex.zero_re,neg_zero,zero_mul,exp_zero,one_mul]
  rfl

/-- Unweighted rigidity, stated without an external field or extra
conditions on the measure. -/
theorem unweighted :
    ∃ μ : Measure ℝ, Feasible μ (ChebValue.value I) ∧
      energy μ = -2*ChebValue.value I ∧
      ∀ ν : Measure ℝ, Feasible ν (ChebValue.value I) → ν = μ := by
  have hF : Differentiable ℂ (fun _ : ℂ => (0:ℂ)) := differentiable_const _
  obtain ⟨μ,H,h,_,_,_,he,hu⟩ := rigidity hF
  have ho (ν : Measure ℝ) (J : ℝ) : objective (fun _ => 0) ν J = J := by
    simp [objective,field]
  have hH := (ho μ H).symm.trans (h.2.trans value_zero)
  subst H
  exact ⟨μ,h.1,he,fun ν hv => ((hu ν _ hv).2.mp ((ho ν _).trans value_zero.symm)).1⟩

#print axioms extension
#print axioms zero
#print axioms unique
#print axioms rigidity
#print axioms unweighted
end ChebUnit
end
