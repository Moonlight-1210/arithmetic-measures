import ChebSample
import ChebFactors

/-!
An obstruction to small L¹ norm for primitives with a rational derivative.
Only the degree of the polynomial part is charged. All coefficients may vary.
-/
noncomputable section
open Real Polynomial Filter MeasureTheory TraceCover TraceRoots TraceMajorant
open scoped Classical
namespace ChebDegree

variable {τ : Measure ℝ} [IsProbabilityMeasure τ] [NullSingletonClass τ] {L R t : ℝ}

omit [NullSingletonClass τ] in
lemma continuous_int (hτ : ∀ᵐ x ∂τ, |x| ≤ R) {f : ℝ → ℝ} (hf : Continuous f) :
    Integrable f τ := by
  have hm : ∀ᵐ x ∂τ, x ∈ Set.Icc (-R) R := hτ.mono (fun _ hx => abs_le.mp hx)
  have hi := hf.continuousOn.integrableOn_compact (μ := τ) (isCompact_Icc (a := -R) (b := R))
  rwa [IntegrableOn,Measure.restrict_eq_self_of_ae_mem hm] at hi

lemma dist_int (hτ : ∀ᵐ x ∂τ, |x| ≤ R) (hpot : BoundedPotential τ L) (w : ℂ) :
    Integrable (fun x : ℝ => log ‖(x:ℂ)-w‖) τ := by
  have hu : Integrable (fun x : ℝ => R+‖w‖ + loss (x-w.re)) τ :=
    (integrable_const _).add (hpot w.re).1
  refine hu.mono' (by apply Measurable.aestronglyMeasurable; fun_prop) ?_
  filter_upwards [hτ,TraceOsc.avoid {w}] with x hx hv
  have hn := abs_pos.mpr (sub_ne_zero.mpr (hv w (Finset.mem_singleton_self _)))
  have hr : |x-w.re| ≤ ‖(x:ℂ)-w‖ := Complex.abs_re_le_norm ((x:ℂ)-w)
  have hh := norm_sub_le (x:ℂ) w
  rw [Complex.norm_real,Real.norm_eq_abs] at hh
  rw [Real.norm_eq_abs,loss]
  rw [abs_le]
  constructor
  · linarith [log_le_log hn hr,le_max_right 0 (-log |x-w.re|),abs_nonneg x,norm_nonneg w]
  · linarith [log_le_self (norm_nonneg ((x:ℂ)-w)),le_max_left 0 (-log |x-w.re|)]

variable {A : Finset P} {a : P → ℝ}

omit [IsProbabilityMeasure τ] in
lemma ae_regular (hn : ∀ p ∈ A, p ≠ 0) (hs : ∀ p ∈ A, (p.aroots ℂ).Nodup) :
    ∀ᵐ x : ℝ ∂τ, regular A x := by
  apply (eventually_all_finset A).mpr
  intro p hp
  filter_upwards [TraceOsc.avoid (rootsOf p)] with x hx
  exact (TraceRoots.log_eval (hn p hp) (hs p hp) _ (fun hv => hx _ hv rfl)).1

lemma field_int (hτ : ∀ᵐ x ∂τ, |x| ≤ R) (hpot : BoundedPotential τ L)
    (hn : ∀ p ∈ A, p ≠ 0) (hs : ∀ p ∈ A, (p.aroots ℂ).Nodup)
    (a : P → ℝ) : Integrable (ChebFactors.field A a) τ := by
  unfold ChebFactors.field
  apply integrable_finsetSum
  intro p hp
  have hi : Integrable (fun x : ℝ => logLead p + ∑ w ∈ rootsOf p, log ‖(x:ℂ)-w‖) τ :=
    (integrable_const _).add (integrable_finsetSum _ fun w _ => dist_int hτ hpot w)
  apply (hi.const_mul (a p)).congr
  filter_upwards [TraceOsc.avoid (rootsOf p)] with x hx
  exact congrArg (a p * ·)
    (TraceRoots.log_eval (hn p hp) (hs p hp) (x:ℂ) (fun hv => hx _ hv rfl)).2.symm

open ChebAnchor
variable {ι : Type*} {s : Finset ι} {w : ι → ℂ} {u : ι → ℝ} {G : ℂ[X]}
  {p q : ℝ[X]} {f : ℝ → ℝ}

/-- The real rational presentation is only needed for the interval cover.
The complex representation gives the logarithmic derivative estimate. -/
theorem obstruction (hR : 1 ≤ R) (hτ : ∀ᵐ x ∂τ, |x| ≤ R)
    (hpot : BoundedPotential τ L) (hL : 0 ≤ L)
    (ha : ∀ i ∈ s, 0 ≤ u i)
    (hm : (1:ℝ)/4 ≤ ∑ i ∈ s.filter (fun i => ‖w i‖ < R), u i)
    (hq : q ≠ 0) (hp' : p.natDegree ≤ s.card + G.natDegree)
    (hq' : q.natDegree ≤ s.card + G.natDegree)
    (hd : ∀ x : ℝ, q.eval x ≠ 0 → HasDerivAt f (ratio p q x) x)
    (he : ∀ᵐ x : ℝ ∂τ, ((ratio p q x:ℝ):ℂ) = slope s w u G x)
    (hi : Integrable f τ) (ht : 8 ≤ t)
    (hf : (∫ x, |f x| ∂τ) ≤ (scale t)^2/4) :
    t ≤ 40 * budget R L * ((s.card:ℝ) + G.natDegree + 1) := by
  obtain ⟨hne,hint,hlog⟩ := ChebAnchor.bound hR hτ hpot hL
    (ChebSample.local_mass (G:=G) ha hR hm)
  have hp : p ≠ 0 := by
    obtain ⟨x,hx,hx'⟩ := (he.and hne).exists
    intro h
    rw [← hx,ratio,h] at hx'
    simp at hx'
  have hb := budget_ge hR L
  have hpot' : BoundedPotential τ (budget R L) := fun z =>
    ⟨(hpot z).1,(hpot z).2.trans hb⟩
  have hv : penalty s w u G =ᵐ[τ] (fun x => loss (ratio p q x)) := by
    filter_upwards [he] with x hx
    rw [penalty,← hx,Complex.norm_real,Real.norm_eq_abs,loss]
  have hc := TraceCover.degree_cost hp' hq' hp hq ht (hL.trans hb) hpot' hd hi hf
    (hint.congr hv) (by rw [← integral_congr_ae hv,Nat.cast_add]; exact hlog)
  rwa [Nat.cast_add] at hc

#print axioms field_int
#print axioms obstruction
end ChebDegree
end
