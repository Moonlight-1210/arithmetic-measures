import ChebSharp
import TraceArcsineFour

/-!
Exact saturation at every height. Translate the capacity-one arcsine law
by exp H + exp (-H) - 2 and then invert. We evaluate its logarithmic
potential directly on the circle, both on the interval and at the pole.
-/
noncomputable section
open MeasureTheory Real Polynomial TraceRoots TraceArcsineFour TraceCircleMeasure Filter Metric
open scoped Classical Topology ENNReal ComplexConjugate
namespace ChebEnergy
namespace Interval

def translated (c : ℝ) := law.map (fun x => x+c)

instance (c : ℝ) : IsProbabilityMeasure (translated c) :=
  Measure.isProbabilityMeasure_map (by fun_prop)

instance (c : ℝ) : NullSingletonClass (translated c) := by
  constructor
  intro x
  rw [translated,Measure.map_apply (by fun_prop) (measurableSet_singleton x)]
  have he : (fun y : ℝ => y+c) ⁻¹' {x} = {x-c} := by
    ext y
    exact (eq_sub_iff_add_eq).symm
  rw [he,measure_singleton]

lemma translate_sum (c : ℝ) (s : Multiset ℂ) (x : ℝ) :
    rootSum s (x+c) = rootSum (s.map (fun z => z - c)) x := by
  induction s using Multiset.induction_on with
  | empty => simp [rootSum]
  | cons z s ih =>
    unfold rootSum at ih ⊢
    simp only [Multiset.map_cons,Multiset.sum_cons,ih]
    rw [Complex.ofReal_add,show (x:ℂ)+c-z=x-(z-c) by ring]

lemma translate_int (c : ℝ) (s : Multiset ℂ) :
    Integrable (rootSum s) (translated c) ∧ 0 ≤ ∫ x, rootSum s x ∂translated c := by
  have hx : Measurable (fun x : ℝ => x+c) := by fun_prop
  have hm : Measurable (rootSum s) := by
    induction s using Multiset.induction_on with
    | empty => simp [show rootSum 0 = fun _ => 0 by ext; simp [rootSum]]
    | cons z s ih =>
      rw [show rootSum (z ::ₘ s) = fun x : ℝ => log ‖(x:ℂ)-z‖ + rootSum s x by
        ext x; simp [rootSum]]
      exact Measurable.add (by fun_prop) ih
  rw [translated,integrable_map_measure hm.aestronglyMeasurable hx.aemeasurable,
    integral_map hx.aemeasurable hm.aestronglyMeasurable]
  simp only [Function.comp_def,translate_sum]
  exact root_test _

theorem translate_tests (c : ℝ) : Tests (translated c) 0 := by
  refine ⟨inferInstance,?_,TraceTail.offRoots_of_diffuse⟩
  intro p hp
  have he : (fun x : ℝ => log ‖Polynomial.aeval (x:ℂ) p‖) =ᵐ[translated c]
      (fun x => logLead p + rootSum (p.aroots ℂ) x) := by
    filter_upwards [TraceTail.offRoots_of_diffuse (μ:=translated c) p hp] with x hx
    have hn : (x:ℂ) ∉ p.aroots ℂ := fun hw => hx (Polynomial.mem_aroots.mp hw).2
    rw [fact_eval]
    exact (lead_log_multiset p hp x _ hn).2
  obtain ⟨hi,hl⟩ := translate_int c (p.aroots ℂ)
  refine ⟨((integrable_const _).add hi).congr he.symm,?_⟩
  rw [integral_congr_ae he,integral_add (integrable_const _) hi,integral_const,
    probReal_univ,one_smul,neg_zero,zero_mul]
  exact add_nonneg (TraceArcsine.lead_nonneg hp) hl

lemma formula (t : ℝ) (a b : ℂ) (hm : a*b=1) (hs : a+b=(t:ℂ)-2) :
    (∫ x : ℝ, log |x-t| ∂law) = log (max 1 ‖a‖) + log (max 1 ‖b‖) := by
  have hi := no_atom 0 (show 0 < (1:ℝ) by norm_num)
  have hne (z : ℂ) : ∀ᵐ u ∂ω 0 1, z ≠ u := by rw [ae_iff]; simp
  have he : ∀ᵐ u ∂ω 0 1, log |point u-t| = log ‖a-u‖ + log ‖b-u‖ := by
    filter_upwards [on_sphere,hne a,hne b] with u hu ha hb
    have hu' : ‖u‖ = 1 := by simpa [mem_sphere_iff_norm] using hu
    have hc : u * conj u = 1 := by rw [Complex.mul_conj',hu']; simp
    have hd : ((point u - t:ℝ):ℂ) * u = (a-u)*(b-u) := by
      unfold point
      push_cast
      rw [Complex.re_eq_add_conj]
      linear_combination hc - hm + u*hs
    have hl := congrArg norm hd
    rw [norm_mul,hu',mul_one,norm_mul,Complex.norm_real,Real.norm_eq_abs] at hl
    rw [hl,log_mul (norm_ne_zero_iff.mpr (sub_ne_zero.mpr ha))
      (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hb))]
  have hg : Measurable (fun x : ℝ => log |x-t|) := by fun_prop
  rw [law,integral_map cont.measurable.aemeasurable hg.aestronglyMeasurable,
    integral_congr_ae he,integral_add (TraceCircleMeasure.log_int a 0 1)
      (TraceCircleMeasure.log_int b 0 1),
    potential a 0 one_pos,potential b 0 one_pos,sub_zero,sub_zero]

lemma on_interval {u : ℂ} (hu : ‖u‖ = 1) :
    (∫ x : ℝ, log |x-point u| ∂law) = 0 := by
  have hc : u * conj u = 1 := by rw [Complex.mul_conj',hu]; simp
  have hs : u+conj u=(point u:ℂ)-2 := by
    unfold point
    push_cast
    rw [Complex.re_eq_add_conj]
    ring
  rw [formula _ _ _ hc hs]
  simp [hu]

lemma law_energy : TraceEmbedding.energy law = 0 := by
  have hi := (SmithEnergy.Global.energy_bound TraceArcsineFour.admissible).2.1
  unfold TraceGood.finiteLog at hi
  unfold TraceEmbedding.energy
  rw [integral_prod_symm _ hi]
  have he : ∀ᵐ y ∂law, (∫ x : ℝ, log |x-y| ∂law) = 0 := by
    have hm : Measurable (fun p : ℝ×ℝ => log |p.1-p.2|) := by fun_prop
    apply (ae_map_iff cont.measurable.aemeasurable ?_).mpr
    · filter_upwards [on_sphere] with u hu
      exact on_interval (by simpa [mem_sphere_iff_norm] using hu)
    exact measurableSet_eq_fun (hm.stronglyMeasurable.integral_prod_left' (μ:=law)).measurable
      measurable_const
  simpa using integral_congr_ae he

theorem translate_energy (c : ℝ) : TraceEmbedding.energy (translated c) = 0 := by
  have hg : Measurable (fun u : ℝ × ℝ => log |u.1-u.2|) := by fun_prop
  have hf : Measurable (fun x : ℝ => x+c) := by fun_prop
  unfold TraceEmbedding.energy translated
  rw [Measure.map_prod_map _ _ hf hf,integral_map (hf.prodMap hf).aemeasurable
    hg.aestronglyMeasurable]
  simp only [Prod.map_fst,Prod.map_snd,add_sub_add_right_eq_sub]
  exact law_energy

def offset (H : ℝ) := exp H + exp (-H) - 2

theorem translate_height {H : ℝ} (hH : 0 ≤ H) :
    height (translated (offset H)) 0 = H := by
  have h : Measurable (fun x : ℝ => log |x + ((0:ℤ):ℝ)|) := by fun_prop
  rw [height,translated,integral_map (by fun_prop) h.aestronglyMeasurable]
  have hm : (-(exp H:ℂ)) * (-(exp (-H):ℂ)) = 1 := by
    rw [neg_mul_neg,← Complex.ofReal_mul,← Real.exp_add,add_neg_cancel,Real.exp_zero,
      Complex.ofReal_one]
  have hs : (-(exp H:ℂ)) + (-(exp (-H):ℂ)) = ((-offset H:ℝ):ℂ)-2 := by
    unfold offset
    push_cast
    ring
  simp only [Int.cast_zero,add_zero]
  simp_rw [← sub_neg_eq_add _ (offset H)]
  rw [formula _ _ _ hm hs,norm_neg,norm_neg,Complex.norm_real,Complex.norm_real,
    Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (exp_pos _),abs_of_pos (exp_pos _),
    max_eq_right (Real.one_le_exp_iff.mpr hH),max_eq_left (Real.exp_le_one_iff.mpr
      (neg_nonpos.mpr hH)),Real.log_exp,Real.log_one,add_zero]

end Interval

open ChebEnergy.Interval

/-- The explicit equality case is the reciprocal image of an arcsine law. -/
def witness (H : ℝ) := (translated (offset H)).map (mob 0 0)

/-- Every height has an exact equality case, also saturating the linear test. -/
theorem every_height {H : ℝ} (hH : 0 ≤ H) :
    Tests (witness H) H ∧ TraceEmbedding.energy (witness H) = -2 * H ∧
      height (witness H) 0 = -H := by
  have ht := translate_tests (offset H)
  have hb := mob_tests le_rfl ht 0 0
  have he := mob_energy le_rfl ht 0 0
  have hs := mob_height (translated (offset H)) 0 0
  rw [translate_height hH,zero_add] at hb
  rw [translate_height hH,translate_energy,zero_sub,← neg_mul] at he
  rw [translate_height hH,neg_zero] at hs
  exact ⟨hb,he,hs⟩

/-- For positive height the equality example is bounded away from zero
and infinity. -/
theorem witness_bounds {H : ℝ} (hH : 0 < H) :
    0 < offset H ∧ ∀ᵐ x : ℝ ∂witness H, x ∈ Set.Icc ((4 + offset H)⁻¹) ((offset H)⁻¹) := by
  have hp : 0 < offset H := by
    unfold offset
    apply pos_of_mul_pos_right _ (exp_pos H).le
    have hs : exp (-H) * exp H = 1 := by rw [← exp_add,neg_add_cancel,exp_zero]
    nlinarith [sq_pos_of_pos (sub_pos.mpr (Real.one_lt_exp_iff.mpr hH))]
  refine ⟨hp,?_⟩
  let c := offset H
  have hx : Measurable (fun x : ℝ => x+c) := by fun_prop
  have hu : ∀ᵐ x : ℝ ∂law, x ≤ 4 := by
    apply (ae_map_iff cont.measurable.aemeasurable measurableSet_Iic).mpr
    filter_upwards [on_sphere] with u hu
    have hn : ‖u‖ = 1 := by simpa [mem_sphere_iff_norm] using hu
    have h := (abs_le.mp ((Complex.abs_re_le_norm u).trans hn.le)).2
    unfold point
    linarith
  have hb : ∀ᵐ x : ℝ ∂translated c, x ∈ Set.Icc c (4+c) := by
    apply (ae_map_iff hx.aemeasurable measurableSet_Icc).mpr
    filter_upwards [nonnegative,hu] with x hn hu'
    exact ⟨le_add_of_nonneg_left hn,add_le_add_left hu' _⟩
  refine (ae_map_iff (mob_meas 0 0).aemeasurable measurableSet_Icc).mpr ?_
  filter_upwards [hb] with x hx'
  simp only [mob,Int.cast_zero,add_zero]
  exact ⟨inv_anti₀ (hp.trans_le hx'.1) hx'.2,
    inv_anti₀ hp hx'.1⟩

#print axioms Interval.translate_tests
#print axioms Interval.translate_energy
#print axioms Interval.translate_height
#print axioms every_height
#print axioms witness_bounds
end ChebEnergy
