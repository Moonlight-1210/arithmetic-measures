import ChebEnergy
import TraceLimit
import Mathlib.Algebra.Polynomial.Reverse

noncomputable section
open MeasureTheory Real Polynomial TraceConsequences TraceRoots
open scoped Classical Topology ENNReal
namespace ChebEnergy

/-- An integer fractional linear change of variable. -/
def mob (q r : ℤ) (x : ℝ) := (x + q)⁻¹ + r

def height (μ : Measure ℝ) (q : ℤ) := ∫ x : ℝ, log |x + q| ∂μ

def pull (q r : ℤ) (p : P) : P := ((p.comp (X + C r)).reverse).comp (X + C q)

variable {μ : Measure ℝ} {H : ℝ} {p : P}

lemma mob_meas (q r : ℤ) : Measurable (mob q r) := by unfold mob; fun_prop

lemma pull_ne (q r : ℤ) (hp : p ≠ 0) : pull q r p ≠ 0 := by
  rw [pull,comp_X_add_C_ne_zero_iff,Ne,reverse_eq_zero,← Ne.eq_def,comp_X_add_C_ne_zero_iff]
  exact hp

lemma pull_degree (q r : ℤ) (p : P) : (pull q r p).natDegree ≤ p.natDegree := by
  simp only [pull,natDegree_comp,natDegree_X_add_C,mul_one]
  have h := (p.comp (X+C r)).reverse_natDegree_le
  rw [natDegree_comp,natDegree_X_add_C,mul_one] at h
  exact h

lemma pull_eval (q r : ℤ) (p : P) {x : ℝ} (hx : x + q ≠ 0) :
    aeval (x:ℂ) (pull q r p) =
      aeval (mob q r x : ℂ) p * ((x+q:ℝ):ℂ)^p.natDegree := by
  let y := ((x+q:ℝ):ℂ)
  have hy : y ≠ 0 := Complex.ofReal_ne_zero.mpr hx
  let := invertibleOfNonzero (inv_ne_zero hy)
  have he := eval₂_reverse_mul_pow (algebraMap ℤ ℂ) (y⁻¹) (p.comp (X + C r))
  rw [invOf_eq_inv,inv_inv,← aeval_def,← aeval_def,aeval_comp,natDegree_comp,
      natDegree_X_add_C,mul_one,inv_pow,← div_eq_mul_inv,div_eq_iff (pow_ne_zero _ hy)] at he
  simpa [pull,aeval_comp,mob,y] using he

lemma shift_log (q : ℤ) (x : ℝ) :
    log ‖aeval (x:ℂ) (X + C q)‖ = log |x + q| := by
  rw [show aeval (x:ℂ) (X+C q) = ((x+q:ℝ):ℂ) by simp,Complex.norm_real,Real.norm_eq_abs]

lemma shift_ne (q : ℤ) : (X+C q : P) ≠ 0 := by
  intro h
  have h' := congrArg natDegree h
  rw [natDegree_X_add_C,natDegree_zero] at h'
  exact one_ne_zero h'

lemma shift_int (hm : Tests μ H) (q : ℤ) :
    Integrable (fun x : ℝ => log |x+q|) μ :=
  ((hm.2.1 _ (shift_ne q)).1).congr (Filter.Eventually.of_forall (shift_log q))

lemma height_bound (hm : Tests μ H) (q : ℤ) : 0 ≤ H + height μ q := by
  have h := (hm.2.1 _ (shift_ne q)).2
  simp only [shift_log,natDegree_X_add_C,Nat.cast_one,mul_one] at h
  unfold height
  linarith

lemma no_pole (hm : Tests μ H) (q : ℤ) : ∀ᵐ x : ℝ ∂μ, x+q ≠ 0 := by
  filter_upwards [hm.2.2 _ (shift_ne q)] with x hx
  intro h
  exact hx (by rw [show aeval (x:ℂ) (X+C q) = ((x+q:ℝ):ℂ) by simp,h]; simp)

lemma pull_log (hm : Tests μ H) (q r : ℤ) (hp : p ≠ 0) :
    ∀ᵐ x : ℝ ∂μ, aeval (mob q r x : ℂ) p ≠ 0 ∧
      log ‖aeval (mob q r x : ℂ) p‖ = log ‖aeval (x:ℂ) (pull q r p)‖ -
        (p.natDegree:ℝ) * log |x+q| := by
  filter_upwards [no_pole hm q,hm.2.2 _ (pull_ne q r hp)] with x hx h
  rw [pull_eval q r p hx] at h ⊢
  have hp' := (mul_ne_zero_iff.mp h).1
  refine ⟨hp',?_⟩
  rw [norm_mul,log_mul (norm_ne_zero_iff.mpr hp') (norm_ne_zero_iff.mpr
    (mul_ne_zero_iff.mp h).2),norm_pow,log_pow,Complex.norm_real,Real.norm_eq_abs]
  ring

theorem mob_tests (hH : 0 ≤ H) (hm : Tests μ H) (q r : ℤ) :
    Tests (μ.map (mob q r)) (H + height μ q) := by
  have := hm.1
  have hf := (mob_meas q r).aemeasurable (μ:=μ)
  refine ⟨μ.isProbabilityMeasure_map hf,?_,?_⟩
  · intro p hp
    have hc : Measurable (fun x : ℝ => log ‖aeval (x:ℂ) p‖) :=
      (p.continuous_aeval.comp Complex.continuous_ofReal).norm.measurable.log
    have he := (pull_log hm q r hp).mono (fun _ h => h.2)
    obtain ⟨hi,hl⟩ := hm.2.1 _ (pull_ne q r hp)
    have hs := (shift_int hm q).const_mul (p.natDegree:ℝ)
    rw [integrable_map_measure hc.aestronglyMeasurable hf,integral_map hf hc.aestronglyMeasurable]
    refine ⟨(hi.sub hs).congr (Filter.EventuallyEq.symm he),?_⟩
    rw [integral_congr_ae he,integral_sub hi hs,integral_const_mul]
    have hd : ((pull q r p).natDegree:ℝ) ≤ p.natDegree := by exact_mod_cast pull_degree q r p
    unfold height
    linarith [mul_le_mul_of_nonneg_left hd hH]
  intro p hp
  have h : MeasurableSet {x : ℝ | aeval (x:ℂ) p ≠ 0} :=
    (isOpen_ne_fun (p.continuous_aeval.comp Complex.continuous_ofReal) continuous_const).measurableSet
  exact (ae_map_iff hf h).mpr ((pull_log hm q r hp).mono (fun _ h => h.1))

lemma mob_inverse (μ : Measure ℝ) (q r : ℤ) :
    (μ.map (mob q r)).map (mob (-r) (-q)) = μ := by
  rw [Measure.map_map (mob_meas _ _) (mob_meas _ _)]
  have he : mob (-r) (-q) ∘ mob q r = id := by
    ext x
    simp [mob]
  rw [he,Measure.map_id]

lemma mob_height (μ : Measure ℝ) (q r : ℤ) :
    height (μ.map (mob q r)) (-r) = -height μ q := by
  have hm : Measurable (fun x : ℝ => log |x + ((-r:ℤ):ℝ)|) := by fun_prop
  rw [height,integral_map (mob_meas _ _).aemeasurable hm.aestronglyMeasurable]
  simp [mob,abs_inv,log_inv,integral_neg,height]

theorem mob_iff (μ : Measure ℝ) (q r : ℤ) (hH : 0 ≤ H) (hK : 0 ≤ H + height μ q) :
    Tests (μ.map (mob q r)) (H + height μ q) ↔ Tests μ H := by
  refine ⟨fun hm => ?_,fun hm => mob_tests hH hm q r⟩
  have h := mob_tests hK hm (-r) (-q)
  rw [mob_inverse,mob_height,← sub_eq_add_neg,add_sub_cancel_right] at h
  exact h

lemma dist_formula (q r : ℤ) {x y : ℝ} (hx : x + q ≠ 0) (hy : y + q ≠ 0) (hxy : x ≠ y) :
    log |mob q r x - mob q r y| = log |x-y| - log |x+q| - log |y+q| := by
  have he : mob q r x - mob q r y = -(x-y) / (x+q) / (y+q) := by
    unfold mob
    field_simp
    ring
  rw [he,abs_div,abs_div,abs_neg,log_div (div_ne_zero (abs_ne_zero.mpr (sub_ne_zero.mpr hxy))
    (abs_ne_zero.mpr hx)) (abs_ne_zero.mpr hy),
    log_div (abs_ne_zero.mpr (sub_ne_zero.mpr hxy)) (abs_ne_zero.mpr hx)]

theorem mob_energy (hH : 0 ≤ H) (hm : Tests μ H) (q r : ℤ) :
    TraceEmbedding.energy (μ.map (mob q r)) =
      TraceEmbedding.energy μ - 2 * height μ q := by
  have := hm.1
  obtain ⟨hn,hi,_⟩ := log_energy_bound hH hm
  have hg : Measurable (fun u : ℝ × ℝ => log |u.1-u.2|) := by fun_prop
  have hf := mob_meas q r
  have he : ∀ᵐ z : ℝ×ℝ ∂μ.prod μ,
      log |mob q r z.1 - mob q r z.2| = log |z.1-z.2| - log |z.1+q| - log |z.2+q| := by
    have hc : Measurable (fun z : ℝ×ℝ => log |mob q r z.1 - mob q r z.2|) := by fun_prop
    have hd : Measurable (fun z : ℝ×ℝ => log |z.1-z.2| - log |z.1+q| - log |z.2+q|) :=
      by fun_prop
    rw [Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun hc hd)]
    filter_upwards [no_pole hm q] with x hx
    have hn' : ∀ᵐ y : ℝ ∂μ, x ≠ y := by
      rw [ae_iff]
      simp
    filter_upwards [no_pole hm q,hn'] with y hy hxy
    exact dist_formula q r hx hy hxy
  have h₁ := (shift_int hm q).comp_fst μ
  have h₂ := (shift_int hm q).comp_snd μ
  unfold TraceGood.finiteLog at hi
  unfold TraceEmbedding.energy height
  rw [Measure.map_prod_map _ _ hf hf,integral_map (hf.prodMap hf).aemeasurable
    hg.aestronglyMeasurable]
  simp only [Prod.map_fst,Prod.map_snd]
  rw [integral_congr_ae he,integral_sub (by exact hi.sub h₁) h₂,
    integral_sub hi h₁,integral_fun_fst (fun x : ℝ => log |x+q|),
    integral_fun_snd (fun x : ℝ => log |x+q|),probReal_univ,one_smul]
  ring

lemma of_admissible (hm : admissible μ) : Tests μ 0 :=
  ⟨hm.1,fun p hp => ⟨hm.2.1.finite _ hp,by simpa using hm.2.1.lower _ hp⟩,hm.2.2⟩

theorem transform (hm : admissible μ) (q r : ℤ) :
    0 ≤ height μ q ∧ Tests (μ.map (mob q r)) (height μ q) ∧
    TraceEmbedding.energy (μ.map (mob q r)) =
      TraceEmbedding.energy μ - 2 * height μ q := by
  have ht := of_admissible hm
  exact ⟨by simpa using height_bound ht q,
    by simpa using mob_tests le_rfl ht q r,mob_energy le_rfl ht q r⟩

lemma height_lower (hm : admissible μ) {q : ℤ} (hq : 0 < (q:ℝ)) :
    log (q:ℝ) ≤ height μ q := by
  have := hm.1
  have h : (∫ _ : ℝ, log (q:ℝ) ∂μ) ≤ height μ q := by
    refine integral_mono_ae (integrable_const _) (shift_int (of_admissible hm) q) ?_
    filter_upwards [hm.2.1.nonnegative] with x hx
    exact log_le_log hq ((le_add_of_nonneg_left hx).trans (le_abs_self _))
  simpa using h

/-- The bound is sharp at arbitrarily large positive heights. -/
theorem sharp (b : ℝ) : ∃ (ν : Measure ℝ) (K : ℝ), b < K ∧ 0 < K ∧
    Tests ν K ∧ TraceEmbedding.energy ν = -2 * K ∧ height ν 0 = -K := by
  let μ := (TraceLimit.optimal : Measure ℝ)
  have ha : admissible μ := TraceLimit.property.1
  have he : TraceEmbedding.energy μ = 0 :=
    (TraceLimit.identify ha TraceLimit.property.2).2.1
  obtain ⟨q,hq⟩ := exists_nat_gt (exp (max b 0))
  have hq' : exp (max b 0) < ((q:ℤ):ℝ) := by simpa using hq
  have hpos := (exp_pos _).trans hq'
  have ht : max b 0 < height μ q :=
    ((Real.lt_log_iff_exp_lt hpos).mpr hq').trans_le (height_lower ha hpos)
  obtain ⟨_,hm,hi⟩ := transform ha q 0
  refine ⟨_,_,(le_max_left _ _).trans_lt ht,(le_max_right _ _).trans_lt ht,hm,?_,?_⟩
  · rw [hi,he]
    ring
  simpa using mob_height μ q 0

theorem optimal_constant {c : ℝ} (h : ∀ (ν : Measure ℝ) (K : ℝ), 0 < K → Tests ν K →
    -c * K ≤ TraceEmbedding.energy ν) : 2 ≤ c := by
  obtain ⟨ν,K,_,hK,hm,he,_⟩ := sharp 0
  have hi := h ν K hK hm
  rw [he] at hi
  exact neg_le_neg_iff.mp ((mul_le_mul_iff_left₀ hK).mp hi)

#print axioms mob_iff
#print axioms mob_energy
#print axioms transform
#print axioms sharp
#print axioms optimal_constant
end ChebEnergy

