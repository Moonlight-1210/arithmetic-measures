import HatBase

/-!
The triangular kernel is the average, over all thresholds, of the
indicator that the two points lie on the same side. Its powers are
positive semidefinite by iterating this decomposition. The first power
gives an exact squared distance between cumulative distribution functions.
-/

noncomputable section
open MeasureTheory Filter Set ChebUnit
open scoped Classical

namespace HatPositive

def splitKernel (n : ℕ) (t : ℝ) (p : ℝ × ℝ) :=
  (Iic t ×ˢ Iic t).indicator (fun q => (k q)^n) p +
  (Ioi t ×ˢ Ioi t).indicator (fun q => (k q)^n) p

lemma length (n : ℕ) (p : ℝ × ℝ) (hp : p ∈ I ×ˢ I) :
    (∫ t in I, splitKernel n t p) = (k p)^(n+1) := by
  let a := min p.1 p.2
  let b := max p.1 p.2
  have ha : a ∈ I := ⟨le_min hp.1.1 hp.2.1,(min_le_left _ _).trans hp.1.2⟩
  have hb : b ∈ I := ⟨hp.1.1.trans (le_max_left _ _),max_le hp.1.2 hp.2.2⟩
  have hex : (fun t => splitKernel n t p) =
      (fun t => (Ici b).indicator (fun _ => (k p)^n) t +
        (Iio a).indicator (fun _ => (k p)^n) t) := by
    ext t
    simp only [splitKernel,indicator,Set.mem_prod,mem_Iic,mem_Ioi,mem_Ici,mem_Iio,
      a,b,max_le_iff,lt_min_iff]
  have h₁ : Ici b ∩ I = Icc b 1 := by
    ext t
    exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,hb.1.trans h.1,h.2⟩⟩
  have h₂ : Iio a ∩ I = Ico 0 a := by
    ext t
    exact ⟨fun h => ⟨h.2.1,h.1⟩,fun h => ⟨h.2,h.1,h.2.le.trans ha.2⟩⟩
  have hi : Integrable (fun _ : ℝ => (k p)^n) (volume.restrict I) := integrable_const _
  rw [hex,integral_add (hi.indicator measurableSet_Ici) (hi.indicator measurableSet_Iio),
    integral_indicator measurableSet_Ici,integral_indicator measurableSet_Iio,
    Measure.restrict_restrict measurableSet_Ici,Measure.restrict_restrict measurableSet_Iio,
    h₁,h₂,setIntegral_const,setIntegral_const,Real.volume_real_Icc_of_le hb.2,
    Real.volume_real_Ico_of_le ha.1,smul_eq_mul,smul_eq_mul,pow_succ]
  have he : 1-b+(a-0) = k p := by
    rcases le_total p.1 p.2 with h|h
    · rw [show a = p.1 from min_eq_left h,show b = p.2 from max_eq_right h,
        k,abs_of_nonpos (sub_nonpos.mpr h)]
      ring
    rw [show a = p.2 from min_eq_right h,show b = p.1 from max_eq_left h,
      k,abs_of_nonneg (sub_nonneg.mpr h)]
    ring
  rw [← add_mul,he,mul_comm]

variable {μ ν : Measure ℝ}

section finite
variable [IsFiniteMeasure μ] [IsFiniteMeasure ν]

omit [IsFiniteMeasure μ] in
lemma supported (hμ : ∀ᵐ x ∂μ, x ∈ I) (hν : ∀ᵐ x ∂ν, x ∈ I) :
    ∀ᵐ p ∂μ.prod ν, p ∈ I ×ˢ I := by
  rw [Measure.ae_prod_iff_ae_ae (show MeasurableSet {p : ℝ × ℝ | p ∈ I ×ˢ I}
    from measurableSet_Icc.prod measurableSet_Icc)]
  exact hμ.mono fun _ hx => hν.mono fun _ hy => ⟨hx,hy⟩

lemma power_int (hμ : ∀ᵐ x ∂μ, x ∈ I) (hν : ∀ᵐ x ∂ν, x ∈ I) (n : ℕ) :
    Integrable (fun p => (k p)^n) (μ.prod ν) := by
  have hc : Continuous (fun p => (k p)^n) := by unfold k; fun_prop
  have hi : IntegrableOn (fun p => (k p)^n) (I ×ˢ I) (μ.prod ν) :=
    hc.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  rwa [IntegrableOn,Measure.restrict_eq_self_of_ae_mem (supported hμ hν)] at hi

lemma split_int (hμ : ∀ᵐ x ∂μ, x ∈ I) (hν : ∀ᵐ x ∂ν, x ∈ I) (n : ℕ) :
    Integrable (fun q : ℝ × ℝ × ℝ => splitKernel n q.1 q.2)
      ((volume.restrict I).prod (μ.prod ν)) := by
  have hi := (power_int hμ hν n).comp_snd (volume.restrict I)
  have h₁ : MeasurableSet {q : ℝ × ℝ × ℝ | q.2 ∈ Iic q.1 ×ˢ Iic q.1} :=
    (measurableSet_le (measurable_fst.comp measurable_snd) measurable_fst).inter
      (measurableSet_le (measurable_snd.comp measurable_snd) measurable_fst)
  have h₂ : MeasurableSet {q : ℝ × ℝ × ℝ | q.2 ∈ Ioi q.1 ×ˢ Ioi q.1} :=
    (measurableSet_lt measurable_fst (measurable_fst.comp measurable_snd)).inter
      (measurableSet_lt measurable_fst (measurable_snd.comp measurable_snd))
  exact (hi.indicator h₁).add (hi.indicator h₂)

def splitAvg (μ ν : Measure ℝ) (n : ℕ) (t : ℝ) :=
  avg (μ.restrict (Iic t)) (ν.restrict (Iic t)) n +
  avg (μ.restrict (Ioi t)) (ν.restrict (Ioi t)) n

lemma recursion (hμ : ∀ᵐ x ∂μ, x ∈ I) (hν : ∀ᵐ x ∂ν, x ∈ I) (n : ℕ) :
    Integrable (splitAvg μ ν n) (volume.restrict I) ∧
    avg μ ν (n+1) = ∫ t in I, splitAvg μ ν n t := by
  have hi := power_int hμ hν n
  have hj := split_int hμ hν n
  have he : splitAvg μ ν n = fun t => ∫ p, splitKernel n t p ∂μ.prod ν := by
    ext t
    unfold splitAvg avg splitKernel
    have hc := measurableSet_Iic (a:=t)
    have ho := measurableSet_Ioi (a:=t)
    rw [Measure.prod_restrict,Measure.prod_restrict,
      integral_add (hi.indicator (hc.prod hc)) (hi.indicator (ho.prod ho)),
      integral_indicator (hc.prod hc),integral_indicator (ho.prod ho)]
  rw [he]
  refine ⟨hj.integral_prod_left,?_⟩
  rw [← integral_prod _ hj,integral_prod_symm _ hj]
  exact integral_congr_ae ((supported hμ hν).mono fun p hp => (length n p hp).symm)

omit [IsFiniteMeasure μ] in
lemma avg_zero : avg μ ν 0 = μ.real univ * ν.real univ := by
  simp only [avg,pow_zero,integral_const,smul_eq_mul,mul_one]
  rw [← univ_prod_univ,measureReal_prod_prod]

lemma diff_zero : diff μ ν 0 = (μ.real univ - ν.real univ)^2 := by
  rw [diff,avg_zero,avg_zero,avg_zero]
  ring

theorem diff_succ (hμ : ∀ᵐ x ∂μ, x ∈ I) (hν : ∀ᵐ x ∂ν, x ∈ I) (n : ℕ) :
    diff μ ν (n+1) = ∫ t in I,
      diff (μ.restrict (Iic t)) (ν.restrict (Iic t)) n +
      diff (μ.restrict (Ioi t)) (ν.restrict (Ioi t)) n := by
  obtain ⟨hi,he⟩ := recursion hμ hμ n
  obtain ⟨hj,hf⟩ := recursion hν hν n
  obtain ⟨hk,hg⟩ := recursion hμ hν n
  rw [diff,he,hf,hg,← integral_const_mul,← integral_add hi hj,
    ← integral_sub (by exact hi.add hj) (hk.const_mul 2)]
  apply integral_congr_ae
  refine Eventually.of_forall fun t => ?_
  simp only [splitAvg,diff]
  ring

theorem nonneg (hμ : ∀ᵐ x ∂μ, x ∈ I) (hν : ∀ᵐ x ∂ν, x ∈ I) (n : ℕ) :
    0 ≤ diff μ ν n := by
  induction n generalizing μ ν with
  | zero => rw [diff_zero]; exact sq_nonneg _
  | succ n ih =>
    rw [diff_succ hμ hν n]
    exact integral_nonneg fun t =>
      add_nonneg (ih (ae_restrict_of_ae hμ) (ae_restrict_of_ae hν))
        (ih (ae_restrict_of_ae hμ) (ae_restrict_of_ae hν))
end finite

theorem one [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : ∀ᵐ x ∂μ, x ∈ I) (hν : ∀ᵐ x ∂ν, x ∈ I) :
    diff μ ν 1 = 2 * ∫ t in I, (μ.real (Iic t) - ν.real (Iic t))^2 := by
  rw [diff_succ hμ hν 0,← integral_const_mul]
  apply integral_congr_ae
  refine Eventually.of_forall fun t => ?_
  simp only [diff_zero,measureReal_restrict_apply_univ,← compl_Iic,
    measureReal_compl measurableSet_Iic,probReal_univ]
  ring

#print axioms recursion
#print axioms diff_succ
#print axioms nonneg
#print axioms one
end HatPositive
