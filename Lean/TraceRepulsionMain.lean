import TraceLimit
import TraceRepulsion

noncomputable section
open MeasureTheory Filter Polynomial TraceRoots TraceExceptions TraceNormalize TraceEmpirical
open Real SmithEnergy TraceLimit
open scoped Classical ENNReal Topology
namespace TraceRepulsion

/-- The chordal normalization grows at most linearly. -/
lemma linear_a : ∃ C : ℝ, ∀ x : ℝ, 0 ≤ x → |a x| ≤ C*(1+x) := by
  refine ⟨2,fun x hx => ?_⟩
  rw [abs_of_nonneg (a_nonneg x)]
  have hd : LogKernel.d (x:ℂ) ≤ (1+x)^2 := by
    rw [LogKernel.d,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hx]
    linarith
  have h := log_le_log (LogKernel.dp (x:ℂ)) hd
  rw [Real.log_pow] at h
  push_cast at h
  unfold a
  linarith [Real.log_le_sub_one_of_pos (show 0 < 1+x by linarith)]

variable {R S : ℕ → P}
  (hR : ∀ n, Target (R n)) (hinj : Function.Injective R)
  (ht : Tendsto (fun n => TraceExceptions.mean (R n)) atTop (𝓝 dualValue))
  (hS : ∀ n, Target (S n)) (hinjS : Function.Injective S)
  (htS : Tendsto (fun n => TraceExceptions.mean (S n)) atTop (𝓝 dualValue))

include hR hinj ht hS hinjS htS in
/-- Common limit for ordered log-distance statistics. The two arrays need
not be disjoint and may even coincide at infinitely many indices. -/
theorem extremal_pair :
    Tendsto (fun n => pair (R n) (S n)) atTop (𝓝 0) := by
  obtain ⟨hn,hl,_⟩ := SmithEnergy.Global.energy_bound property.1
  have he := (identify property.1 property.2).2.1
  have hr := empirical hR hinj ht
  have hs := empirical hS hinjS htS
  exact pair_tendsto hR hS hr.1 hs.1 (hr.2 a cont_a linear_a) (hs.2 a cont_a linear_a)
    (a_int property.1) hl he

include hR hinj ht in
theorem extremal_discr :
    Tendsto (fun n => log |((R n).discr : ℝ)| / ((R n).natDegree : ℝ)^2)
      atTop (𝓝 0) := by
  apply (extremal_pair hR hinj ht hR hinj ht).congr'
  exact Eventually.of_forall fun n => pair_discr (hR n)

include hR hinj ht hS hinjS htS in
theorem extremal_resultant (hne : ∀ᶠ n in atTop, R n ≠ S n) :
    Tendsto (fun n => log |((resultant (R n) (S n) (R n).natDegree
      (S n).natDegree : ℤ) : ℝ)| / (((R n).natDegree : ℝ) * (S n).natDegree))
      atTop (𝓝 0) := by
  apply (extremal_pair hR hinj ht hS hinjS htS).congr'
  exact hne.mono fun n hn => pair_resultant (hR n) (hS n) hn

#print axioms extremal_pair
#print axioms extremal_discr
#print axioms extremal_resultant
end TraceRepulsion

