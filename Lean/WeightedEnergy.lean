import LogMixture

/-! Equal-mass negative definiteness, in the form needed for finite
weighted sums of arbitrary diffuse distributions, with the target a probability. -/
noncomputable section
open MeasureTheory Real Finset
open scoped Classical
namespace LogMixture
open LogKernel

variable {ι : Type*} {s : Finset ι} {w : ι → ℝ} {f : ι → Measure ℂ}

lemma self (hw : ∀ i ∈ s, 0 ≤ w i) (hf : ∀ i ∈ s, IsFiniteMeasure (f i))
    (hg : ∀ i ∈ s, ∀ j ∈ s, good (f i) (f j)) :
    good (mix s w f) (mix s w f) ∧ energy (mix s w f) (mix s w f) =
      ∑ i ∈ s, ∑ j ∈ s, w i * w j * energy (f i) (f j) := by
  have := finite w hf
  have hr (i : ι) (h : i ∈ s) := by
    have := hf i h
    exact right hw hf (hg i h)
  have hl := left hw hf (fun i h => (hr i h).1)
  refine ⟨hl.1,hl.2.trans ?_⟩
  refine sum_congr rfl fun i hi => ?_
  rw [(hr i hi).2, mul_sum]
  exact sum_congr rfl fun _ _ => (mul_assoc _ _ _).symm

theorem weighted (ν : Measure ℂ) [IsProbabilityMeasure ν] [NullSingletonClass ν]
    (hν : Integrable (fun x => log (LogKernel.d x)) ν) (hg : good ν ν)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hf : ∀ i ∈ s, IsFiniteMeasure (f i))
    (hd : ∀ i ∈ s, NullSingletonClass (f i))
    (ht : ∀ i ∈ s, Integrable (fun x => log (LogKernel.d x)) (f i))
    (hm : ∀ i ∈ s, good ν (f i))
    (hb : ∀ i ∈ s, ∀ j ∈ s, good (f i) (f j))
    {M : ℝ} (hM : M = ∑ i ∈ s, w i * (f i).real Set.univ) :
    energy ν ν * M^2 -
      2*M*(∑ i ∈ s, w i * energy ν (f i)) +
      ∑ i ∈ s, ∑ j ∈ s, w i * w j * energy (f i) (f j) ≤ 0 := by
  have hpos : 0 ≤ M := hM.symm ▸ sum_nonneg (fun i h => mul_nonneg (hw i h) measureReal_nonneg)
  let a : Unit → ℝ := fun _ => M
  let b : Unit → Measure ℂ := fun _ => ν
  let t : Finset Unit := {()}
  have ha (i : Unit) (_h : i ∈ t) : 0 ≤ a i := hpos
  have hc (i : Unit) (_h : i ∈ t) : IsFiniteMeasure (b i) := by unfold b; infer_instance
  have := finite w hf
  have := diffuse w hd
  have := finite a hc
  have := diffuse (f:=b) (s:=t) a (fun _ _ => by unfold b; infer_instance)
  have htgt : (mix t a b).real Set.univ = (mix s w f).real Set.univ := by
    rw [mass ha hc,mass hw hf]
    simpa [t,a,b] using hM
  have h1 := self ha hc (fun _ _ _ _ => hg)
  have h2 := self hw hf hb
  have h3 := right hw hf hm
  have h4 := left (ν:=mix s w f) ha hc (fun _ _ => h3.1)
  have h5 := conditional_negative (mix t a b) (mix s w f)
    (integrable a (fun _ _ => hν)) (integrable w ht) h1.1 h2.1 h4.1 htgt
  rw [h1.2,h2.2,h4.2] at h5
  simp only [t,sum_singleton,a,b,h3.2] at h5
  linarith

#print axioms self
#print axioms weighted
end LogMixture
