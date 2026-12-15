import TraceNormalizeValue
import CompactOpt

/-!
The compact alternative at the unnormalized dual supremum.
The index set allows any finite number of distinct lower cutoffs
for the same nonzero polynomial. Strict separation is impossible
because a strict pointwise gap on the compact interval is uniform.
-/

noncomputable section
open MeasureTheory Real TraceNormalize TraceRoots
open scoped Classical
namespace TraceAttainDual

abbrev X := Set.Icc (0:ℝ) TraceTail.cutoff
abbrev J := {p : TraceRoots.P // p ≠ 0} × ℕ

def f (i : J) : C(X,ℝ) where
  toFun := fun x => log (max (exp (-(i.2:ℝ))) ‖Polynomial.aeval (x:ℂ) i.1.val‖)
  continuous_toFun := by
    have hc : Continuous (fun x : X => Polynomial.aeval (x:ℂ) i.1.val) :=
      (i.1.val.continuous_aeval.comp Complex.continuous_ofReal).comp continuous_subtype_val
    exact (continuous_const.max hc.norm).log
      (fun _ => (lt_of_lt_of_le (exp_pos _) (le_max_left _ _)).ne')

def F : C(X,ℝ) where
  toFun := fun x => dualValue - (x:ℝ)
  continuous_toFun := continuous_const.sub continuous_subtype_val

lemma f_apply (i : J) (x : X) :
    f i x = log (max (exp (-(i.2:ℝ))) ‖Polynomial.aeval (x:ℂ) i.1.val‖) := rfl

lemma F_apply (x : X) : F x = dualValue - (x:ℝ) := rfl

lemma X_nonempty : Nonempty X := ⟨⟨0,le_rfl,TraceTail.cutoff_pos.le⟩⟩

lemma lower {x : X} {i : J} (hr : Polynomial.aeval (x:ℂ) i.1.val ≠ 0) :
    log ‖Polynomial.aeval (x:ℂ) i.1.val‖ ≤ f i x :=
  log_le_log (norm_pos_iff.mpr hr) (le_max_right _ _)

theorem noGap : CompactDual.NoGap f F := by
  have := X_nonempty
  intro s w hw
  let G : X → ℝ := fun x => F x + ∑ i ∈ s, w i * f i x
  have hc : Continuous G := by unfold G; fun_prop
  obtain ⟨z,_,hz⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hc.continuousOn
  have hr : Raw s (fun i => i.1.val) w X (dualValue - G z) := by
    refine ⟨fun i _ => i.1.property,hw,?_⟩
    intro x hx hreg
    let y : X := ⟨x,hx⟩
    have he : G y ≤ G z := hz (Set.mem_univ y)
    change dualValue - x + (∑ i ∈ s, w i * f i y) ≤ G z at he
    have hs : (∑ i ∈ s, w i * log ‖Polynomial.aeval (x:ℂ) i.1.val‖) ≤
        ∑ i ∈ s, w i * f i y :=
      Finset.sum_le_sum fun i hi =>
        mul_le_mul_of_nonneg_left (lower (x:=y) (i:=i) (hreg i hi)) (hw i hi).le
    linarith
  have h := hr.globalize_any.le_value
  exact ⟨z,show 0 ≤ G z by linarith⟩

theorem simultaneous :
    ∃ μ : ProbabilityMeasure X, 0 ≤ CompactDual.expect F μ ∧
      ∀ i, 0 ≤ CompactDual.expect (f i) μ := by
  have := X_nonempty
  exact CompactDual.simultaneous noGap

#print axioms noGap
#print axioms simultaneous
end TraceAttainDual
end
