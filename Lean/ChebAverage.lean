import TraceCircleMeasure

/-! Exact averaging on complex circles, including circles passing through
roots. The coefficient signs are arbitrary. Only regular points of the
circle are needed for the upper bound. -/
noncomputable section
open Real Filter MeasureTheory Polynomial TraceRoots TraceMajorant TraceCircleMeasure
open scoped Classical

namespace ChebAverage

variable {A : Finset P} {t M : ℝ}

lemma on_circle (x : ℂ) {r : ℝ} (hr : 0 ≤ r) :
    ∀ᵐ z ∂ω x r, ‖z-x‖ = r := by
  have hm : MeasurableSet {z : ℂ | ¬ ‖z-x‖ = r} :=
    (measurableSet_eq_fun (f:=fun z : ℂ => ‖z-x‖) (g:=fun _ => r)
      (by fun_prop) measurable_const).compl
  rw [ae_iff,ω,Measure.smul_apply,
    Measure.map_apply (continuous_circleMap _ _).measurable hm]
  have he : circleMap x r ⁻¹' {z : ℂ | ¬ ‖z-x‖ = r} = ∅ := by
    ext u
    simp [hr]
  rw [he,measure_empty,smul_zero]

lemma single {p : P} (hn : p ≠ 0) (hs : (p.aroots ℂ).Nodup)
    (x : ℂ) (ht : 0 < t) :
    (∀ᵐ z ∂ω x (t^2), aeval z p ≠ 0) ∧
    Integrable (fun z : ℂ => log ‖aeval z p‖) (ω x (t^2)) ∧
    (∫ z : ℂ, log ‖aeval z p‖ ∂ω x (t^2)) = truncated p x t := by
  have hr : 0 < t^2 := sq_pos_of_pos ht
  have := no_atom x hr
  have hreg : ∀ᵐ z ∂ω x (t^2), z ∉ (rootsOf p : Set ℂ) := by
    rw [ae_iff]
    simpa using (rootsOf p).finite_toSet.measure_zero (ω x (t^2))
  let f (w z : ℂ) := log ‖w-z‖
  have hc (w : ℂ) (_ : w ∈ rootsOf p) : Integrable (f w) (ω x (t^2)) :=
    log_int w x _
  have hi := integrable_finsetSum (rootsOf p) hc
  have he : (fun z : ℂ => log ‖aeval z p‖) =ᵐ[ω x (t^2)]
      (fun z => logLead p + ∑ w ∈ rootsOf p, f w z) := by
    filter_upwards [hreg] with z hz
    rw [(log_eval hn hs z hz).2]
    exact congrArg (logLead p + ·) (Finset.sum_congr rfl fun w _ => congrArg log (norm_sub_rev _ _))
  refine ⟨hreg.mono fun z hz => (log_eval hn hs z hz).1,
    ((integrable_const _).add hi).congr he.symm,?_⟩
  rw [integral_congr_ae he,integral_add (integrable_const _) hi,integral_const,
    probReal_univ,one_smul,integral_finsetSum _ hc,truncated]
  refine congrArg (logLead p + ·) (Finset.sum_congr rfl fun w _ => ?_)
  rw [norm_sub_rev x]
  exact potential w x hr

theorem weighted (hn : ∀ p ∈ A, p ≠ 0) (hs : ∀ p ∈ A, (p.aroots ℂ).Nodup)
    (a : P → ℝ) (x : ℂ) (ht : 0 < t) :
    (∀ᵐ z ∂ω x (t^2), regular A z) ∧
    Integrable (fun z : ℂ => ∑ p ∈ A, a p * log ‖aeval z p‖) (ω x (t^2)) ∧
    (∫ z : ℂ, ∑ p ∈ A, a p * log ‖aeval z p‖ ∂ω x (t^2)) =
      ∑ p ∈ A, a p * truncated p x t := by
  have h (p : P) (hp : p ∈ A) := single (hn p hp) (hs p hp) x ht
  have hi (p : P) (hp : p ∈ A) :
      Integrable (fun z : ℂ => a p * log ‖aeval z p‖) (ω x (t^2)) :=
    (h p hp).2.1.const_mul _
  refine ⟨(eventually_all_finset A).mpr (fun p hp => (h p hp).1),
    integrable_finsetSum A hi,?_⟩
  rw [integral_finsetSum A hi]
  exact Finset.sum_congr rfl fun p hp => by rw [integral_const_mul,(h p hp).2.2]

theorem bound_complex {x : ℂ} (hn : ∀ p ∈ A, p ≠ 0)
    (hs : ∀ p ∈ A, (p.aroots ℂ).Nodup) (a : P → ℝ) (ht : 0 < t)
    (hu : ∀ z : ℂ, ‖z-x‖ = t^2 → regular A z →
      ∑ p ∈ A, a p * log ‖aeval z p‖ ≤ M) :
    ∑ p ∈ A, a p * truncated p x t ≤ M := by
  obtain ⟨hr,hi,he⟩ := weighted hn hs a x ht
  rw [← he]
  have h := integral_mono_ae hi (integrable_const M)
    ((on_circle x (sq_nonneg t)).and hr |>.mono fun z hz => hu z hz.1 hz.2)
  simpa only [integral_const,probReal_univ,one_smul] using h

theorem bound {x : ℝ} (hn : ∀ p ∈ A, p ≠ 0)
    (hs : ∀ p ∈ A, (p.aroots ℂ).Nodup) (a : P → ℝ) (ht : 0 < t)
    (hu : ∀ z : ℂ, ‖z-(x:ℂ)‖ = t^2 → regular A z →
      ∑ p ∈ A, a p * log ‖aeval z p‖ ≤ M) :
    ∑ p ∈ A, a p * truncated p x t ≤ M :=
  bound_complex hn hs a ht hu

#print axioms single
#print axioms weighted
#print axioms bound_complex
#print axioms bound
end ChebAverage
