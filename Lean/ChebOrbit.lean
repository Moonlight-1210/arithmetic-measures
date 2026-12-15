import RootSplitEnergy
import TraceRepulsionFinite

/-!
Circle smoothing for a primitive irreducible integer polynomial, allowing
arbitrary complex roots and non-unit leading coefficient. The self-energy
retains the full discriminant contribution. -/
noncomputable section
open MeasureTheory Filter Real Polynomial TraceRoots TraceNormalize
open TraceCircleMeasure RootSplit RootSplit.Circle
open scoped Classical ENNReal
namespace ChebOrbit

def σ (R : P) (L : ℝ) : Measure ℂ :=
  scale (R.natDegree:ℝ)⁻¹ (circles rootsOf (exp (-L)) R)

def H (R : P) (L : ℝ) := (logLead R + L) / R.natDegree

variable {R p : P} {L : ℝ}

lemma pos (hR : Factor R) : 0 < (R.natDegree : ℝ) := by exact_mod_cast hR.degree

theorem probability (hR : Factor R) (L : ℝ) : IsProbabilityMeasure (σ R L) := by
  constructor
  rw [σ,scale,Measure.smul_apply,smul_eq_mul,ENNReal.ofReal_inv_of_pos (pos hR),
    ENNReal.ofReal_natCast]
  change (R.natDegree:ℝ≥0∞)⁻¹ * (∑ z ∈ rootsOf R, ω z (exp (-L))) Set.univ = 1
  simp only [Measure.finsetSum_apply,measure_univ,
    Finset.sum_const,nsmul_eq_mul,mul_one,count_roots hR.simple]
  exact ENNReal.inv_mul_cancel (by exact_mod_cast hR.degree.ne') (by finiteness)

theorem diffuse (R : P) (L : ℝ) : NullSingletonClass (σ R L) := by
  have h : NullSingletonClass (circles rootsOf (exp (-L)) R : Measure ℂ) := by
    constructor
    intro z
    change (∑ w ∈ rootsOf R, ω w (exp (-L))) {z} = 0
    rw [Measure.finsetSum_apply]
    exact Finset.sum_eq_zero fun w _ => (no_atom w (exp_pos (-L))).measure_singleton z
  exact scale_atomless _ _

theorem good (R : P) (L : ℝ) : LogKernel.good (σ R L) (σ R L) :=
  (scaled_self (by positivity : 0 ≤ (R.natDegree:ℝ)⁻¹)
    (block_energy (exp_pos (-L)) rootsOf R R).1).1

theorem energy_eq (R : P) (L : ℝ) :
    LogKernel.energy (σ R L) (σ R L) = (R.natDegree:ℝ)⁻¹ ^ 2 *
      TracePoisson.pairBlock (rootsOf R) (rootsOf R) (exp (-L)) (exp (-L)) := by
  have hb := block_energy (exp_pos (-L)) rootsOf R R
  exact (scaled_self (by positivity : 0 ≤ (R.natDegree:ℝ)⁻¹) hb.1).2.trans
    (by rw [hb.2])

lemma discr_prod (hR : Factor R) :
    ((R.discr : ℤ) : ℂ) * (R.leadingCoeff : ℂ) *
      (-1)^(R.natDegree * (R.natDegree-1)/2) =
      (R.leadingCoeff:ℂ)^(R.natDegree-1) *
        ((R.aroots ℂ).map fun z => aeval z (derivative R)).prod := by
  let φ := algebraMap ℤ ℂ
  have hφ : Function.Injective φ := FaithfulSMul.algebraMap_injective ℤ ℂ
  have hr := resultant_eq_prod_eval (R.map φ) ((derivative R).map φ) (R.natDegree - 1)
    (natDegree_map_le.trans (natDegree_derivative_le R)) (IsAlgClosed.splits _)
  rw [natDegree_map_eq_of_injective hφ,resultant_map_map,leadingCoeff_map_of_injective hφ,
    resultant_deriv (natDegree_pos_iff_degree_pos.mp hR.degree)] at hr
  unfold φ at hr
  simp only [eval_map_algebraMap] at hr
  simp only [map_mul,map_pow,map_neg,map_one] at hr
  exact (by ring : ((R.discr:ℤ):ℂ) * (R.leadingCoeff:ℂ) *
    (-1)^(R.natDegree * (R.natDegree-1)/2) =
    (-1)^(R.natDegree * (R.natDegree-1)/2) * (R.leadingCoeff:ℂ) * (R.discr:ℂ)).trans hr

theorem log_discr (hR : Factor R) :
    log |(R.discr : ℝ)| =
      (2*(R.natDegree:ℝ)-2)*logLead R +
      ∑ z ∈ rootsOf R, ∑ w ∈ rootsOf R, log ‖z-w‖ := by
  let S := (R.aroots ℂ).map (fun z => aeval z (derivative R))
  have ht (z : ℂ) (hz : z ∈ rootsOf R) := log_deriv hR.irred.ne_zero hR.simple z hz
  have hS : 0 ∉ S := by
    intro h
    obtain ⟨z,hz,he⟩ := Multiset.mem_map.mp h
    exact (ht z (by simpa [rootsOf] using hz)).1 he
  have hc := lc_ne hR.irred.ne_zero
  have ha := congrArg norm (discr_prod hR)
  rw [norm_mul,norm_mul,norm_pow,norm_neg,norm_one,one_pow,mul_one,norm_mul,norm_pow] at ha
  have hs := norm_pos_iff.mpr (Multiset.prod_ne_zero hS)
  have hd := norm_pos_iff.mpr hc
  have hδ : 0 < ‖(R.discr : ℂ)‖ := by
    apply pos_of_mul_pos_left _ hd.le
    rw [ha]
    exact mul_pos (pow_pos hd _) hs
  apply_fun log at ha
  have he : log ‖S.prod‖ =
      ∑ z ∈ rootsOf R, log ‖aeval z (derivative R)‖ := by
    rw [multilog S hS,sum_roots hR.simple,Multiset.map_map]
    rfl
  rw [log_mul hδ.ne' hd.ne',log_mul (pow_pos hd _).ne' hs.ne',log_pow,he,
    Nat.cast_sub hR.degree,Nat.cast_one] at ha
  have hsum := Finset.sum_congr (s₁:=rootsOf R) rfl fun z hz => (ht z hz).2
  rw [hsum,Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,count_roots hR.simple,
    Complex.norm_intCast] at ha
  unfold logLead at *
  linarith

lemma pair_raw (hR : Factor R) (L : ℝ) :
    (∑ z ∈ rootsOf R, ∑ w ∈ rootsOf R, log ‖z-w‖) - R.natDegree * L ≤
      TracePoisson.pairBlock (rootsOf R) (rootsOf R) (exp (-L)) (exp (-L)) := by
  have h (z w : ℂ) : log ‖z-w‖ - (if z = w then L else 0) ≤
      TracePoisson.pair z w (exp (-L)) (exp (-L)) := by
    by_cases he : z = w
    · subst w
      rw [TracePoisson.pair_self _ _ (exp_pos _),if_pos rfl,sub_self,norm_zero,
        log_zero,zero_sub,log_exp]
    rw [if_neg he,sub_zero]
    exact (log_le_log (norm_pos_iff.mpr (sub_ne_zero.mpr he))
      (le_max_right _ _)).trans (TracePoisson.pair_lower _ _ _ _ (exp_pos _) (exp_pos _))
  have hb := Finset.sum_le_sum (s:=rootsOf R) fun z hz =>
    Finset.sum_le_sum (s:=rootsOf R) fun w hw => h z w
  simp only [Finset.sum_sub_distrib,Finset.sum_ite_eq] at hb
  rw [Finset.sum_congr rfl (fun z hz => if_pos hz :
    ∀ z ∈ rootsOf R, (if z ∈ rootsOf R then L else 0) = L),Finset.sum_const,
    nsmul_eq_mul,count_roots hR.simple] at hb
  exact hb

theorem energy (hR : Factor R) (hL : 0 ≤ L) :
    log |(R.discr : ℝ)| / (R.natDegree:ℝ)^2 ≤
      LogKernel.energy (σ R L) (σ R L) + 2 * H R L := by
  have hd := pos hR
  rw [energy_eq,log_discr hR,H]
  field_simp
  linarith [pair_raw hR L,TraceArcsine.lead_nonneg hR.irred.ne_zero,mul_nonneg hd.le hL]

/-- The exact first moment of a polynomial log on an individual circle. -/
def rootLog (s : Multiset ℂ) (x : ℂ) := (s.map fun z => log ‖x-z‖).sum
def clamped (s : Multiset ℂ) (x : ℂ) (L : ℝ) :=
  (s.map fun z => log (max (exp (-L)) ‖x-z‖)).sum

lemma root_circle (s : Multiset ℂ) (x : ℂ) (L : ℝ) :
    Integrable (rootLog s) (ω x (exp (-L))) ∧
    (∫ z, rootLog s z ∂ω x (exp (-L))) = clamped s x L := by
  induction s using Multiset.induction_on with
  | empty => simp [show rootLog 0 = fun _ => 0 by ext; simp [rootLog],clamped]
  | cons a s ih =>
    have he : rootLog (a ::ₘ s) = fun z : ℂ => log ‖a-z‖ + rootLog s z := by
      ext z
      simp [rootLog,norm_sub_rev z a]
    have hi := TraceCircleMeasure.log_int a x (exp (-L))
    rw [he,integral_add hi ih.1,potential a x (exp_pos _),ih.2]
    exact ⟨hi.add ih.1,by simp [clamped,norm_sub_rev a x]⟩

lemma off {μ : Measure ℂ} [NullSingletonClass μ] (hp : p ≠ 0) :
    ∀ᵐ z : ℂ ∂μ, aeval z p ≠ 0 := by
  rw [ae_iff]
  refine measure_mono_null ?_ ((p.aroots ℂ).toFinset.finite_toSet.measure_zero μ)
  intro z hz
  exact Multiset.mem_toFinset.mpr (mem_aroots.mpr ⟨hp,not_not.mp hz⟩)

lemma poly_circle (hp : p ≠ 0) (x : ℂ) (L : ℝ) :
    Integrable (fun z => log ‖aeval z p‖) (ω x (exp (-L))) ∧
    (∫ z, log ‖aeval z p‖ ∂ω x (exp (-L))) = logLead p + clamped (p.aroots ℂ) x L := by
  have := no_atom x (exp_pos (-L))
  have he : (fun z : ℂ => log ‖aeval z p‖) =ᵐ[ω x (exp (-L))]
      (fun z => logLead p + rootLog (p.aroots ℂ) z) := by
    filter_upwards [off (μ:=ω x (exp (-L))) hp] with z hz
    have hn : z ∉ p.aroots ℂ := fun hw => hz (mem_aroots.mp hw).2
    rw [fact_eval]
    exact (lead_log_multiset p hp z _ hn).2
  obtain ⟨hi,hl⟩ := root_circle (p.aroots ℂ) x L
  refine ⟨((integrable_const _).add hi).congr he.symm,?_⟩
  rw [integral_congr_ae he,integral_add (integrable_const _) hi,integral_const,
    probReal_univ,one_smul,hl]

theorem poly_integrable (R : P) (L : ℝ) (hp : p ≠ 0) :
    Integrable (fun z => log ‖aeval z p‖) (σ R L) := by
  unfold σ scale
  apply Integrable.smul_measure _ ENNReal.ofReal_ne_top
  rw [circle_mix]
  exact LogMixture.integrable _ fun z _ => (poly_circle hp z L).1

theorem poly_average (R : P) (L : ℝ) (hp : p ≠ 0) :
    (∫ z, log ‖aeval z p‖ ∂σ R L) =
      (∑ x ∈ rootsOf R, (logLead p + clamped (p.aroots ℂ) x L)) / R.natDegree := by
  rw [σ,scale,integral_smul_measure,ENNReal.toReal_ofReal (by positivity),
    smul_eq_mul,div_eq_inv_mul]
  change _ * (∫ z, log ‖aeval z p‖ ∂∑ x ∈ rootsOf R, ω x (exp (-L))) = _
  rw [integral_finsetSum_measure (fun x _ => (poly_circle hp x L).1)]
  simp_rw [(poly_circle hp _ L).2]

lemma other (hR : Factor R) (hL : 0 ≤ L) (hp : p ≠ 0) (hnd : ¬R ∣ p) :
    -H R L * p.natDegree ≤ ∫ z, log ‖aeval z p‖ ∂σ R L := by
  have hn (x : ℂ) (hx : x ∈ rootsOf R) : aeval x p ≠ 0 := fun he =>
    hnd (hR.divides (z:=x) (mem_aroots.mp (by simpa [rootsOf] using hx :
      x ∈ R.aroots ℂ)).2 he)
  have hr := resultant_bound R p p.natDegree le_rfl hR.irred.ne_zero hR.simple hn
  have hf (x : ℂ) (hx : x ∈ rootsOf R) : log ‖aeval x p‖ ≤
      logLead p + clamped (p.aroots ℂ) x L := by
    have h : x ∉ p.aroots ℂ := fun hw => hn x hx (mem_aroots.mp hw).2
    rw [fact_eval,(lead_log_multiset p hp x _ h).2]
    exact add_le_add_right (Multiset.sum_map_le_sum_map _ _ (fun z hz =>
      log_le_log (norm_pos_iff.mpr (sub_ne_zero.mpr (show x ≠ z by
        intro e; exact h (e.symm ▸ hz)))) (le_max_right _ _))) _
  rw [poly_average R L hp,H]
  have hd := pos hR
  field_simp
  linarith [Finset.sum_le_sum hf,mul_nonneg hL (Nat.cast_nonneg (α:=ℝ) p.natDegree)]

lemma self (hR : Factor R) (L : ℝ) :
    -H R L * R.natDegree ≤ ∫ z, log ‖aeval z R‖ ∂σ R L := by
  have hd := pos hR
  have hr := diagonal R hR.irred.ne_zero hR.simple
  rw [TracePoisson.integralBlock,count_roots hR.simple] at hr
  have hf (x : ℂ) (hx : x ∈ rootsOf R) :
      (∑ z ∈ rootsOf R, log ‖x-z‖) - L ≤ clamped (R.aroots ℂ) x L := by
    have hh (z : ℂ) (_ : z ∈ rootsOf R) : log ‖x-z‖ - (if x=z then L else 0) ≤
        log (max (exp (-L)) ‖x-z‖) := by
      by_cases e : x=z
      · rw [if_pos e,e,sub_self,norm_zero,max_eq_left (exp_pos _).le,log_exp,
          Real.log_zero,zero_sub]
      rw [if_neg e,sub_zero]
      exact log_le_log (norm_pos_iff.mpr (sub_ne_zero.mpr e)) (le_max_right _ _)
    have hh' := Finset.sum_le_sum hh
    rw [Finset.sum_sub_distrib,Finset.sum_ite_eq,if_pos hx,sum_roots hR.simple
      (fun z => log (max (exp (-L)) ‖x-z‖))] at hh'
    exact hh'
  have h := Finset.sum_le_sum hf
  rw [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,count_roots hR.simple] at h
  rw [poly_average R L hR.irred.ne_zero,Finset.sum_add_distrib,Finset.sum_const,
    nsmul_eq_mul,count_roots hR.simple,H]
  field_simp
  linarith

theorem lower (hR : Factor R) (hL : 0 ≤ L) (hp : p ≠ 0) :
    -H R L * p.natDegree ≤ ∫ z, log ‖aeval z p‖ ∂σ R L := by
  induction hn : p.natDegree using Nat.strong_induction_on generalizing p with
  | h n ih =>
  rw [← hn]
  by_cases hd : R ∣ p
  · obtain ⟨q,rfl⟩ := hd
    have hq := right_ne_zero_of_mul hp
    have := diffuse R L
    have he : (fun z : ℂ => log ‖aeval z (R*q)‖) =ᵐ[σ R L]
        (fun z => log ‖aeval z R‖ + log ‖aeval z q‖) := by
      filter_upwards [off (μ:=σ R L) hR.irred.ne_zero,off (μ:=σ R L) hq] with z hz hw
      rw [map_mul,norm_mul,log_mul (norm_ne_zero_iff.mpr hz) (norm_ne_zero_iff.mpr hw)]
    rw [integral_congr_ae he,integral_add (poly_integrable R L hR.irred.ne_zero)
      (poly_integrable R L hq),natDegree_mul hR.irred.ne_zero hq,Nat.cast_add,mul_add]
    have hs : q.natDegree < n := by
      rw [← hn,natDegree_mul hR.irred.ne_zero hq]
      exact Nat.lt_add_of_pos_left hR.degree
    exact add_le_add (self hR L) (ih q.natDegree hs hq rfl)
  exact other hR hL hp hd

theorem tests (hR : Factor R) (hL : 0 ≤ L) (hp : p ≠ 0) :
    Integrable (fun z => log ‖aeval z p‖) (σ R L) ∧
    -H R L * p.natDegree ≤ (∫ z, log ‖aeval z p‖ ∂σ R L) ∧
    ∀ᵐ z ∂σ R L, aeval z p ≠ 0 := by
  have := diffuse R L
  exact ⟨poly_integrable _ _ hp,lower hR hL hp,off hp⟩

lemma discr_ne (hR : Factor R) : R.discr ≠ 0 := by
  have hs : 0 ∉ (R.aroots ℂ).map (fun z => aeval z (derivative R)) := by
    intro h
    obtain ⟨z,hz,he⟩ := Multiset.mem_map.mp h
    exact (log_deriv hR.irred.ne_zero hR.simple z (by simpa [rootsOf] using hz)).1 he
  have hn := mul_ne_zero (pow_ne_zero (R.natDegree-1) (lc_ne hR.irred.ne_zero))
    (Multiset.prod_ne_zero hs)
  rw [← discr_prod hR] at hn
  intro h
  simp [h] at hn

lemma energy_nn (hR : Factor R) (hL : 0 ≤ L) :
    0 ≤ LogKernel.energy (σ R L) (σ R L) + 2 * H R L := by
  refine le_trans (div_nonneg (Real.log_nonneg ?_) (sq_nonneg _)) (energy hR hL)
  exact_mod_cast Int.one_le_abs (discr_ne hR)

lemma log_moment (R : P) (L : ℝ) :
    Integrable (fun z => log (LogKernel.d z)) (σ R L) :=
  (circle_log_moment rootsOf R (exp (-L))).smul_measure ENNReal.ofReal_ne_top

#print axioms discr_ne
#print axioms energy_nn
#print axioms log_moment
#print axioms poly_average
#print axioms tests

#print axioms probability
#print axioms diffuse
#print axioms good
#print axioms log_discr
#print axioms energy
end ChebOrbit

