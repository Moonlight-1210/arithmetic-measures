import ChebTransfer

/-!
The comparison is stated against every lower cutoff of the logarithmic
potential. It does not rely on assignments of a real value to the log of
zero or to a divergent integral. Even the logarithmic moment of the swept
probability is recovered from comparison with a smoothed orbit.
-/
noncomputable section
open MeasureTheory Filter Real Polynomial TraceRoots TraceNormalize TraceEmbedding
open ChebSweep
open scoped Classical Topology ENNReal
namespace ChebPotTests

def clip (z : ℂ) (n : ℕ) (x : ℂ) := log (max (exp (-(n:ℝ))) ‖z-x‖)

def Comparison (ν σ : Measure ℂ) (B : ℝ) : Prop :=
  ∀ (z : ℂ) (n : ℕ), U σ z ≤ (∫ x, clip z n x ∂ν) + B

variable {ν σ : Measure ℂ} {B : ℝ}

lemma clip_pos (z : ℂ) (n : ℕ) (x : ℂ) : 0 < max (exp (-(n:ℝ))) ‖z-x‖ :=
  lt_max_of_lt_left (exp_pos _)

lemma clip_cont (z : ℂ) (n : ℕ) : Continuous (clip z n) :=
  (continuous_const.max (by fun_prop)).log (fun x => (clip_pos z n x).ne')

lemma clip_nonneg (z x : ℂ) : 0 ≤ clip z 0 x := by
  unfold clip
  apply log_nonneg
  simp

lemma clip_lb (z : ℂ) (n : ℕ) (x : ℂ) : -(n:ℝ) ≤ clip z n x := by
  simpa only [clip,Real.log_exp] using
    log_le_log (exp_pos (-(n:ℝ))) (le_max_left _ ‖z-x‖)

lemma clip_decr (z x : ℂ) {a b : ℕ} (hab : a ≤ b) : clip z b x ≤ clip z a x :=
  log_le_log (clip_pos _ _ _) (max_le_max
    (exp_le_exp.mpr (neg_le_neg (Nat.cast_le.mpr hab))) le_rfl)

lemma clip_upper (z w x : ℂ) : clip z 0 x ≤ log (1 + ‖z-w‖) + clip w 0 x := by
  have hx : 1 ≤ max (1:ℝ) ‖w-x‖ := le_max_left _ _
  simp only [clip,Nat.cast_zero,neg_zero,exp_zero]
  rw [← log_mul (by positivity) (zero_lt_one.trans_le hx).ne']
  apply log_le_log (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
  have h := le_mul_of_one_le_right (norm_nonneg (z-w)) hx
  refine max_le ?_ ?_
  · nlinarith [norm_nonneg (z-w)]
  have hd : ‖z-x‖ ≤ ‖z-w‖ + ‖w-x‖ := by
    simpa only [sub_add_sub_cancel] using norm_add_le (z-w) (w-x)
  linarith [le_max_right (1:ℝ) ‖w-x‖]

variable [IsProbabilityMeasure ν]

lemma clip_int {w : ℂ} (hi : Integrable (clip w 0) ν) (z : ℂ) (n : ℕ) :
    Integrable (clip z n) ν := by
  have hc : Integrable (fun x => log (1 + ‖z-w‖) + clip w 0 x + (n:ℝ)) ν :=
    ((integrable_const _).add hi).add (integrable_const _)
  apply hc.mono' (clip_cont _ _).aestronglyMeasurable
  refine Eventually.of_forall fun x => ?_
  rw [Real.norm_eq_abs]
  apply abs_le.mpr
  constructor
  · linarith [clip_lb z n x,clip_nonneg z x,clip_upper z w x]
  linarith [clip_decr z x (Nat.zero_le n),clip_upper z w x,Nat.cast_nonneg (α:=ℝ) n]

/-- Removal of all lower cutoffs at one point. The zeroth cutoff supplies
the integrable majorant on an unbounded domain. -/
theorem remove {z : ℂ} {b : ℝ} (hi : Integrable (clip z 0) ν)
    (h : ∀ n, b ≤ ∫ x, clip z n x ∂ν) :
    (∀ᵐ x ∂ν, z ≠ x) ∧ Integrable (fun x => log ‖z-x‖) ν ∧ b ≤ U ν z := by
  let H := fun (n : ℕ) (x : ℂ) => ENNReal.ofReal (clip z 0 x - clip z n x)
  let G := fun x => ⨆ n, H n x
  have hm (n : ℕ) : Measurable (H n) :=
    ((clip_cont _ _).sub (clip_cont _ _)).measurable.ennreal_ofReal
  have hmono : Monotone H := by
    intro a b hab x
    exact ENNReal.ofReal_le_ofReal (sub_le_sub_left (clip_decr z x hab) _)
  have hG : Measurable G := Measurable.iSup hm
  have hb : (∫⁻ x, G x ∂ν) ≤ ENNReal.ofReal ((∫ x, clip z 0 x ∂ν) - b) := by
    unfold G
    rw [lintegral_iSup hm hmono]
    refine iSup_le fun n => ?_
    have hh : 0 ≤ᵐ[ν] (fun x => clip z 0 x - clip z n x) :=
      Eventually.of_forall fun x => sub_nonneg.mpr (clip_decr z x (Nat.zero_le n))
    unfold H
    rw [← ofReal_integral_eq_lintegral_ofReal (f := fun x => clip z 0 x - clip z n x)
      (hi.sub (clip_int hi z n)) hh,integral_sub hi (clip_int hi z n)]
    exact ENNReal.ofReal_le_ofReal (sub_le_sub_left (h n) _)
  have hfin := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hb
  have hlt := ae_lt_top hG hfin
  have haz : ∀ᵐ x ∂ν, z ≠ x := by
    filter_upwards [hlt] with x hx
    intro he
    obtain ⟨n,hbig⟩ := exists_nat_gt (G x).toReal
    have hd := (ENNReal.ofReal_le_iff_le_toReal hx.ne).mp
      (show ENNReal.ofReal (clip z 0 x - clip z n x) ≤ G x from le_iSup (fun k => H k x) n)
    simp only [clip,he,sub_self,norm_zero,max_eq_left (exp_pos _).le,log_exp,
      Nat.cast_zero,neg_zero] at hd
    linarith
  have he : (fun x => clip z 0 x - (G x).toReal) =ᵐ[ν] (fun x => log ‖z-x‖) := by
    filter_upwards [haz] with x hx
    have ht : Tendsto (fun n : ℕ => exp (-(n:ℝ))) atTop (𝓝 0) :=
      tendsto_exp_neg_atTop_nhds_zero.comp tendsto_natCast_atTop_atTop
    have hp := norm_pos_iff.mpr (sub_ne_zero.mpr hx)
    obtain ⟨n,hsmall⟩ := (ht.eventually (gt_mem_nhds hp)).exists
    have heq : clip z n x = log ‖z-x‖ := by rw [clip,max_eq_right hsmall.le]
    have hmax : G x = H n x := by
      refine le_antisymm (iSup_le fun k => ?_) (le_iSup (fun k => H k x) n)
      apply ENNReal.ofReal_le_ofReal
      apply sub_le_sub_left
      rw [heq]
      exact log_le_log hp (le_max_right _ _)
    rw [hmax]
    unfold H
    rw [ENNReal.toReal_ofReal (sub_nonneg.mpr (clip_decr z x (Nat.zero_le n))),heq]
    ring
  have hint := integrable_toReal_of_lintegral_ne_top hG.aemeasurable hfin
  refine ⟨haz,(hi.sub hint).congr he,?_⟩
  rw [U,← integral_congr_ae he,integral_sub hi hint,integral_toReal hG.aemeasurable hlt]
  have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top hb
  rw [ENNReal.toReal_ofReal (sub_nonneg.mpr (h 0))] at hh
  linarith

def FiniteAtAll (μ : Measure ℂ) : Prop :=
  ∀ z : ℂ, Integrable (fun x => log ‖z-x‖) μ

theorem resolve (hs : Comparison ν σ B) (hu : ∃ z, B < U σ z) :
    NullSingletonClass ν ∧ FiniteAtAll ν ∧ ∀ z, U σ z ≤ U ν z + B := by
  obtain ⟨w,hw⟩ := hu
  have hi : Integrable (clip w 0) ν := by
    by_contra h
    have h' := hs w 0
    rw [integral_undef h,zero_add] at h'
    exact hw.not_ge h'
  have he (z : ℂ) := remove (clip_int hi z 0) (fun n => sub_le_iff_le_add.mpr (hs z n))
  refine ⟨⟨fun z => ?_⟩,fun z => (he z).2.1,fun z => sub_le_iff_le_add.mp (he z).2.2⟩
  have hz := ae_iff.mp (he z).1
  exact measure_mono_null (fun x hx => by
    show ¬z ≠ x
    exact not_not.mpr (Set.mem_singleton_iff.mp hx).symm) hz

open RootSplit RootSplit.Circle TraceCircleMeasure

omit [IsProbabilityMeasure ν] in
theorem orbit_finite (R : P) (L : ℝ) : FiniteAtAll (ChebOrbit.σ R L) := by
  intro z
  unfold ChebOrbit.σ scale
  apply Integrable.smul_measure _ ENNReal.ofReal_ne_top
  rw [circle_mix]
  exact LogMixture.integrable _ fun x _ => TraceCircleMeasure.log_int z x _

omit [IsProbabilityMeasure ν] in
theorem orbit_U (R : P) (L : ℝ) (z : ℂ) :
    U (ChebOrbit.σ R L) z =
      (∑ x ∈ rootsOf R, log (max (exp (-L)) ‖z-x‖)) / R.natDegree := by
  rw [U,ChebOrbit.σ,scale,integral_smul_measure,ENNReal.toReal_ofReal (by positivity),
    smul_eq_mul,div_eq_inv_mul]
  change _ * (∫ y, log ‖z-y‖ ∂∑ x ∈ rootsOf R, ω x (exp (-L))) = _
  rw [integral_finsetSum_measure (fun x _ => TraceCircleMeasure.log_int z x _)]
  simp_rw [TraceCircleMeasure.potential z _ (exp_pos (-L))]

variable {R : P} {L : ℝ}

omit [IsProbabilityMeasure ν] in
lemma orbit_lb (hR : Factor R) (L : ℝ) (z : ℂ) {m : ℝ} (hm : 0 < m)
    (hb : ∀ x ∈ rootsOf R, m ≤ ‖z-x‖) : log m ≤ U (ChebOrbit.σ R L) z := by
  rw [orbit_U,le_div_iff₀ (ChebOrbit.pos hR)]
  have h := Finset.sum_le_sum (s:=rootsOf R) fun x hx =>
    log_le_log hm ((hb x hx).trans (le_max_right (exp (-L)) _))
  rw [Finset.sum_const,nsmul_eq_mul,count_roots hR.simple,mul_comm] at h
  exact h

omit [IsProbabilityMeasure ν] in
lemma root_bound (R : P) : ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ rootsOf R, ‖x‖ ≤ M := by
  obtain ⟨b,hb⟩ := ((rootsOf R).finite_toSet.image (fun z => ‖z‖)).bddAbove
  exact ⟨max 0 b,le_max_left _ _,fun x hx =>
    (hb (Set.mem_image_of_mem _ hx)).trans (le_max_right _ _)⟩

omit [IsProbabilityMeasure ν] in
theorem orbit_large (hR : Factor R) (L B : ℝ) : ∃ z, B < U (ChebOrbit.σ R L) z := by
  obtain ⟨M,hM,hb⟩ := root_bound R
  let z := ((M+exp (B+1):ℝ) : ℂ)
  refine ⟨z,lt_of_lt_of_le (show B < log (exp (B+1)) by rw [log_exp]; linarith)
    (orbit_lb hR L z (exp_pos _) ?_)⟩
  intro x hx
  have h : ‖z‖ = M+exp (B+1) := by
    unfold z
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  linarith [norm_le_norm_sub_add z x,hb x hx]

open ChebOrbit

omit [IsProbabilityMeasure ν] in
lemma root_mean (hi : FiniteAtAll ν) (s : Multiset ℂ) :
    Integrable (rootLog s) ν ∧ (∫ z, rootLog s z ∂ν) = (s.map (U ν)).sum := by
  induction s using Multiset.induction_on with
  | empty => simp [show rootLog 0 = fun _ => 0 by ext; simp [rootLog]]
  | cons a s ih =>
    have he : rootLog (a ::ₘ s) = fun z : ℂ => log ‖a-z‖ + rootLog s z := by
      ext z
      simp [rootLog,norm_sub_rev z a]
    rw [he,integral_add (hi a) ih.1,ih.2,Multiset.map_cons,Multiset.sum_cons]
    exact ⟨(hi a).add ih.1,rfl⟩

lemma poly_mean [NullSingletonClass ν] (hi : FiniteAtAll ν) {p : P} (hp : p ≠ 0) :
    Integrable (fun z => log ‖aeval z p‖) ν ∧
    (∫ z, log ‖aeval z p‖ ∂ν) = logLead p + ((p.aroots ℂ).map (U ν)).sum := by
  have he : (fun z : ℂ => log ‖aeval z p‖) =ᵐ[ν]
      (fun z => logLead p + rootLog (p.aroots ℂ) z) := by
    filter_upwards [off (μ:=ν) hp] with z hz
    have hn : z ∉ p.aroots ℂ := fun hw => hz (mem_aroots.mp hw).2
    rw [fact_eval]
    exact (lead_log_multiset p hp z _ hn).2
  obtain ⟨hi',hl⟩ := root_mean hi (p.aroots ℂ)
  refine ⟨((integrable_const _).add hi').congr he.symm,?_⟩
  rw [integral_congr_ae he,integral_add (integrable_const _) hi',integral_const,
    probReal_univ,one_smul,hl]

/-- Single-root comparison controls all integer polynomial tests with
their actual multiplicities. -/
theorem poly_comparison [NullSingletonClass ν] [IsProbabilityMeasure σ]
    [NullSingletonClass σ] (hi : FiniteAtAll ν) (hj : FiniteAtAll σ)
    (hs : ∀ z, U σ z ≤ U ν z + B) {p : P} (hp : p ≠ 0) :
    (∫ z, log ‖aeval z p‖ ∂σ) ≤ (∫ z, log ‖aeval z p‖ ∂ν) + B * p.natDegree := by
  rw [(poly_mean hi hp).2,(poly_mean hj hp).2]
  have hh := Multiset.sum_map_le_sum_map (U σ) (fun z => U ν z + B)
    (s:=p.aroots ℂ) (fun z _ => hs z)
  rw [Multiset.sum_map_add,TraceExceptions.sum_const_root] at hh
  linarith

variable {ρ : Measure ℝ} [IsProbabilityMeasure ρ]

/-- There are no test, moment or atomlessness assumptions on the real
probability in this implication. -/
theorem tests (hR : Factor R) (hL : 0 ≤ L)
    (hs : Comparison (emb ρ) (ChebOrbit.σ R L) B) :
    ChebEnergy.Tests ρ (H R L + B) := by
  obtain ⟨hn,hi,hu⟩ := resolve hs (orbit_large hR L B)
  have := ChebOrbit.probability hR L
  have := ChebOrbit.diffuse R L
  refine ⟨inferInstance,?_,?_⟩
  · intro p hp
    obtain ⟨ht,_⟩ := poly_mean hi hp
    have hm : Measurable (fun z : ℂ => log ‖aeval z p‖) :=
      p.continuous_aeval.norm.measurable.log
    have hl := (ChebOrbit.lower hR hL hp).trans
      (poly_comparison hi (orbit_finite _ _) hu hp)
    rw [emb,integrable_map_measure hm.aestronglyMeasurable
      Complex.measurable_ofReal.aemeasurable] at ht
    rw [emb,integral_map Complex.measurable_ofReal.aemeasurable
      hm.aestronglyMeasurable] at hl
    exact ⟨ht,by linarith⟩
  intro p hp
  have hm : MeasurableSet {z : ℂ | aeval z p ≠ 0} :=
    (isOpen_ne_fun p.continuous_aeval continuous_const).measurableSet
  exact (ae_map_iff Complex.measurable_ofReal.aemeasurable hm).mp (off (μ:=emb ρ) hp)

/-- An integrable upper bound for the error made by replacing a distant
truncated log potential with the logarithm of the distance scale. -/
def err (M : ℝ) (n : ℕ) (x : ℂ) := log (1 + (M + ‖x‖) / ((n:ℝ)+1))

lemma err_bound {M : ℝ} (hM : 0 ≤ M) (n : ℕ) (x : ℂ) :
    ‖err M n x‖ ≤ log (2+M) + clip 0 0 x := by
  have hd : 1 ≤ (n:ℝ)+1 := by simp
  have hb : 1 ≤ max (1:ℝ) ‖x‖ := le_max_left _ _
  simp only [err,clip,zero_sub,norm_neg,Nat.cast_zero,neg_zero,exp_zero]
  rw [Real.norm_eq_abs,abs_of_nonneg (log_nonneg (le_add_of_nonneg_right (by positivity))),
    ← log_mul (by positivity) (zero_lt_one.trans_le hb).ne']
  apply log_le_log (by positivity)
  have h := div_le_self (show 0 ≤ M+‖x‖ by positivity) hd
  linarith [le_mul_of_one_le_right hM hb,le_max_right (1:ℝ) ‖x‖]

lemma err_limit {M : ℝ} (hM : 0 ≤ M) (hi : Integrable (clip 0 0) ν) :
    Tendsto (fun n => ∫ x, err M n x ∂ν) atTop (𝓝 0) := by
  have hm (n : ℕ) : Measurable (err M n) := by unfold err; fun_prop
  have hb : Integrable (fun x => log (2+M) + clip 0 0 x) ν :=
    (integrable_const _).add hi
  have hlim (x : ℂ) : Tendsto (fun n => err M n x) atTop (𝓝 0) := by
    have hn : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop :=
      tendsto_atTop_mono (fun n => le_add_of_nonneg_right (by norm_num))
        tendsto_natCast_atTop_atTop
    have ht := ((tendsto_const_nhds (x := (M+‖x‖))).div_atTop hn).const_add 1
    simpa only [err,add_zero,log_one] using ht.log (by norm_num)
  simpa using tendsto_integral_of_dominated_convergence (F:=err M) (f:=fun _ => (0:ℝ)) _
    (fun n => (hm n).aestronglyMeasurable) hb
    (fun n => Eventually.of_forall (err_bound hM n)) (Eventually.of_forall hlim)

theorem nonneg (hR : Factor R) (hs : Comparison ν (ChebOrbit.σ R L) B) : 0 ≤ B := by
  obtain ⟨M,hM,hb⟩ := root_bound R
  obtain ⟨w,hw⟩ := orbit_large hR L B
  have hi : Integrable (clip w 0) ν := by
    by_contra h
    have h' := hs w 0
    rw [integral_undef h,zero_add] at h'
    exact hw.not_ge h'
  have ht := (err_limit hM (clip_int hi 0 0)).const_add B
  rw [add_zero] at ht
  apply ge_of_tendsto ht
  refine Eventually.of_forall fun n => ?_
  let m := (n:ℝ)+1
  let z := ((m+M:ℝ):ℂ)
  have hm : 0 < m := by unfold m; positivity
  have hm' : 1 ≤ m := by simp [m]
  have hz : ‖z‖ = m+M := by
    unfold z
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  have hlow : log m ≤ U (ChebOrbit.σ R L) z :=
    orbit_lb hR L z hm (fun x hx => by linarith [norm_le_norm_sub_add z x,hb x hx])
  have he : Integrable (err M n) ν := by
    have hbound : Integrable (fun x => log (2+M) + clip 0 0 x) ν :=
      (integrable_const _).add (clip_int hi 0 0)
    exact hbound.mono' (show Measurable (err M n) by unfold err; fun_prop).aestronglyMeasurable
      (Eventually.of_forall (err_bound hM n))
  have hk : ∀ x, clip z 0 x ≤ log m + err M n x := by
    intro x
    simp only [clip,Nat.cast_zero,neg_zero,exp_zero]
    change _ ≤ log m + log (1 + (M + ‖x‖) / m)
    rw [← log_mul hm.ne' (by positivity),mul_add,mul_one,mul_div_cancel₀ _ hm.ne']
    exact log_le_log (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
      (max_le (by linarith [norm_nonneg x]) (by linarith [norm_sub_le z x]))
  have hh := integral_mono (clip_int hi z 0) ((integrable_const (log m)).add he) hk
  simp only [Pi.add_apply] at hh
  rw [integral_add (integrable_const _) he,integral_const,probReal_univ,one_smul] at hh
  linarith [hs z 0]

theorem transfer (hR : Factor R) (hL : 0 ≤ L)
    (hs : Comparison (emb ρ) (ChebOrbit.σ R L) B) :
    0 ≤ LogKernel.gap (emb ρ) (ChebOrbit.σ R L) ∧
    LogKernel.gap (emb ρ) (ChebOrbit.σ R L) + log |(R.discr:ℝ)| / (R.natDegree:ℝ)^2 ≤
      TraceEmbedding.energy ρ + 2 * (H R L + B) := by
  have hh : 0 ≤ H R L :=
    div_nonneg (add_nonneg (TraceArcsine.lead_nonneg hR.irred.ne_zero) hL) (by positivity)
  exact ChebOrbit.transfer hR hL (add_nonneg hh (nonneg hR hs)) (tests hR hL hs)
    (Eventually.of_forall (resolve hs (orbit_large hR L B)).2.2)

#print axioms remove
#print axioms resolve
#print axioms orbit_U
#print axioms poly_comparison
#print axioms tests
#print axioms nonneg
#print axioms transfer
end ChebPotTests

