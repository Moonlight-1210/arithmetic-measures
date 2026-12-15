import TraceChain
import TracePlane

/-!
Logarithmic derivative control for the trace objective, including nonreal
poles and zeros. No common bound on the size of the roots is needed.
-/
noncomputable section
open MeasureTheory Real Filter TraceRoots TraceMajorant TraceArcsine TraceBridge TraceChain
open TraceCover Polynomial
open scoped Classical
namespace TraceOsc

variable {A B : Finset P} {a : P → ℝ} {b : ℝ}

def L (p : P) (z : ℂ) := aeval z (derivative p) / aeval z p

def G (B : Finset P) (a : P → ℝ) (z : ℂ) := 1 - ∑ p ∈ B, (a p:ℂ)*L p z

def points (B : Finset P) : Finset (Σ _ : P, ℂ) := B.sigma rootsOf

def H := 8/log 2 + 1

lemma H_pos : 0 < H := by unfold H; positivity

lemma cast_eval (p : P) (x : ℝ) : (((Q p).eval x : ℝ) : ℂ) = aeval (x:ℂ) p := by
  change Complex.ofRealHom (eval x (Q p)) = _
  rw [← Polynomial.eval₂_at_apply,← eval_map,Q,Polynomial.map_map,aeval_def,eval_map]
  have hh : Complex.ofRealHom.comp (algebraMap ℤ ℝ) = algebraMap ℤ ℂ :=
    Subsingleton.elim _ _
  rw [hh]
  rfl

lemma actual (a : P → ℝ) (b x : ℝ) (hr : regular B x) :
    ((deriv (slack B a b) x : ℝ):ℂ) = G B a x := by
  have he (p : P) (hp : p ∈ B) : (Q p).eval x ≠ 0 := by
    intro h
    exact hr p hp (by rw [← cast_eval,h,Complex.ofReal_zero])
  have h₁ (p : P) (hp : p ∈ B) :
      HasDerivAt (fun y => a p*log |(Q p).eval y|)
        (a p*((Q (derivative p)).eval x / (Q p).eval x)) x := by
    have h := (((Q p).hasDerivAt x).log (he p hp)).const_mul (a p)
    simpa only [Q,Real.log_abs,derivative_map] using h
  have h₂ := (hasDerivAt_id' x).fun_sub ((HasDerivAt.fun_sum h₁).const_add b)
  unfold slack dual
  simp_rw [real_aeval]
  rw [h₂.deriv]
  simp only [Complex.ofReal_sub,Complex.ofReal_one,Complex.ofReal_sum,Complex.ofReal_mul,
    Complex.ofReal_div,cast_eval,G,L]

lemma numerator (B : Finset P) (a : P → ℝ) :
    ∃ N : ℂ[X], N.natDegree ≤ D B ∧ ∀ z, regular B z →
      N.eval z = G B a z * ∏ p ∈ B, aeval z p := by
  induction B using Finset.induction_on with
  | empty => exact ⟨1,by simp,by simp [G]⟩
  | @insert i B hi ih =>
    obtain ⟨N,hd,he⟩ := ih
    let φ := algebraMap ℤ ℂ
    let Q₀ := ∏ p ∈ B, p.map φ
    have hQ : Q₀.natDegree ≤ D B := (natDegree_prod_le _ _).trans
      (Finset.sum_le_sum fun p _ => Polynomial.natDegree_map_le)
    refine ⟨i.map φ * N - C (a i:ℂ) * (derivative i).map φ * Q₀,?_,?_⟩
    · rw [D,Finset.sum_insert hi]
      apply (natDegree_sub_le _ _).trans
      exact max_le (natDegree_mul_le.trans (Nat.add_le_add natDegree_map_le hd))
        (natDegree_mul_le.trans (Nat.add_le_add ((natDegree_C_mul_le _ _).trans
          (natDegree_map_le.trans ((natDegree_derivative_le _).trans (Nat.sub_le _ _)))) hQ))
    intro z hr
    have hx := hr i (Finset.mem_insert_self _ _)
    have hr' : regular B z := fun p hp => hr p (Finset.mem_insert_of_mem hp)
    unfold Q₀ φ
    simp only [eval_sub,eval_mul,eval_prod,eval_C,eval_map_algebraMap,he z hr',
      G,Finset.prod_insert hi,Finset.sum_insert hi,L]
    field_simp
    ring

lemma log_deriv_eq (p : P) (z : ℂ) (hp : aeval z p ≠ 0) (hn : (p.aroots ℂ).Nodup) :
    L p z = ∑ w ∈ rootsOf p, (z-w)⁻¹ := by
  have hx : eval z (p.map (algebraMap ℤ ℂ)) ≠ 0 := by rw [eval_map_algebraMap]; exact hp
  have he := (IsAlgClosed.splits _).eval_derivative_div_eval_of_ne_zero hx
  rw [derivative_map,eval_map_algebraMap,eval_map_algebraMap,← aroots_def] at he
  simp only [one_div] at he
  change L p z = (((p.aroots ℂ).toFinset.val).map fun w => (z-w)⁻¹).sum
  rw [Multiset.toFinset_val, Multiset.dedup_eq_self.mpr hn]
  exact he

lemma count (ho : Ordinary A a b) (hb : B ⊆ A) : (points B).card = D B := by
  rw [points,Finset.card_sigma]
  exact Finset.sum_congr rfl fun p hp => count_roots (ho.simple p (hb hp))

lemma sample (ho : Ordinary A a b) (hb : B ⊆ A) :
    ∃ z : ℂ, ‖z‖ ≤ 100*H ∧ regular B z ∧ 1/2 ≤ ‖G B a z‖ ∧
      (∑ p ∈ B, ∑ w ∈ rootsOf p, ‖z-w‖⁻¹) ≤ (D B:ℝ)+1 := by
  let d := (D B:ℝ)+1
  have hd : 0 < d := by unfold d; positivity
  let W := fun i : Σ _ : P, ℂ => a i.1+d⁻¹
  have hw (i) (hi : i ∈ points B) : 0 ≤ W i :=
    add_nonneg (ho.nonneg _ (hb (Finset.mem_sigma.mp hi).1)) (by positivity)
  have hdeg : (∑ i ∈ points B, a i.1) ≤ 8/log 2 := by
    rw [points,Finset.sum_sigma]
    refine le_trans ?_ (degree_bound ho)
    refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hb
      (fun p hp _ => mul_nonneg (Nat.cast_nonneg _) (ho.nonneg p hp)))
    refine le_of_eq (Finset.sum_congr rfl fun p hp => ?_)
    change (∑ _w ∈ rootsOf p, a p) = _
    rw [Finset.sum_const,nsmul_eq_mul,count_roots (ho.simple p (hb hp))]
  have hmass : (∑ i ∈ points B, W i) ≤ H := by
    unfold W H
    rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,count ho hb]
    apply add_le_add hdeg
    rw [← div_eq_mul_inv,div_le_one hd]
    unfold d
    linarith
  obtain ⟨z,hz,hne,hb'⟩ := TracePlane.basepoint (points B) (fun i => i.2) W hw H_pos hmass
  have hreg : regular B z := by
    intro p hp
    have hh : z ∉ rootsOf p := fun hi =>
      hne ⟨p,z⟩ (Finset.mem_sigma.mpr ⟨hp,hi⟩) rfl
    exact (TraceRoots.log_eval (ho.nonzero p (hb hp)) (ho.simple p (hb hp)) _ hh).1
  unfold W at hb'
  simp_rw [add_mul,Finset.sum_add_distrib,← Finset.mul_sum] at hb'
  have h₁ : 0 ≤ ∑ i ∈ points B, a i.1 * ‖z-i.2‖⁻¹ :=
    Finset.sum_nonneg fun i hi => mul_nonneg
      (ho.nonneg _ (hb (Finset.mem_sigma.mp hi).1)) (by positivity)
  have h₂ : 0 ≤ ∑ i ∈ points B, ‖z-i.2‖⁻¹ := Finset.sum_nonneg fun _ _ => by positivity
  refine ⟨z,hz,hreg,?_,?_⟩
  · have hu : ‖∑ p ∈ B, (a p:ℂ)*L p z‖ ≤ ∑ i ∈ points B, a i.1 * ‖z-i.2‖⁻¹ := by
      rw [points,Finset.sum_sigma]
      refine norm_sum_le_of_le _ (fun p hp => ?_)
      change _ ≤ ∑ w ∈ rootsOf p, a p * ‖z-w‖⁻¹
      rw [norm_mul,Complex.norm_real,norm_of_nonneg (ho.nonneg p (hb hp)),
        log_deriv_eq p z (hreg p hp) (ho.simple p (hb hp)),← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (norm_sum_le_of_le _ (fun _ _ => by rw [norm_inv]))
        (ho.nonneg p (hb hp))
    have hh := norm_sub_norm_le (1:ℂ) (∑ p ∈ B, (a p:ℂ)*L p z)
    rw [norm_one] at hh
    unfold G
    linarith [mul_nonneg (inv_nonneg.mpr hd.le) h₂]
  have hu : d⁻¹ * (∑ i ∈ points B, ‖z-i.2‖⁻¹) ≤ 1 := by linarith
  rw [inv_mul_le_iff₀ hd,mul_one,points,Finset.sum_sigma] at hu
  exact hu

def M (x : ℝ) := 1 + 100*H + |x|

lemma M_nn (x : ℝ) : 0 ≤ M x := by unfold M; have := H_pos; positivity

lemma compare_log {r t u : ℝ} (hr : 0 < r) (ht : 0 < t) (hu : 0 ≤ u)
    (hle : r ≤ t + u) :
    log r - log t ≤ 1 + u + max 0 (-log t) := by
  by_cases h : 1 ≤ t
  · have hh : r ≤ (1+u)*t := by nlinarith
    have hl := Real.log_le_log hr hh
    rw [Real.log_mul (by positivity) ht.ne'] at hl
    linarith [Real.log_le_self (show 0 ≤ 1+u by linarith),le_max_left 0 (-log t)]
  have hu' : r ≤ 1+u := by linarith
  linarith [Real.log_le_self hr.le,le_max_right 0 (-log t)]

lemma root_estimates {x : ℝ} {z w : ℂ} (hz : ‖z‖ ≤ 100*H)
    (hne : z ≠ w) (hx : x ≠ w.re) :
    log ‖z-w‖ - log ‖(x:ℂ)-w‖ ≤ M x + loss (x-w.re) ∧
    log ‖(x:ℂ)-w‖ - log ‖z-w‖ ≤ M x + ‖z-w‖⁻¹ := by
  have h₁ : 0 < ‖z-w‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have h₂ : |x-w.re| ≤ ‖(x:ℂ)-w‖ := Complex.abs_re_le_norm ((x:ℂ)-w)
  have h₃ := abs_pos.mpr (sub_ne_zero.mpr hx)
  have h₄ := h₃.trans_le h₂
  have h₅ : ‖z-(x:ℂ)‖ ≤ 100*H + |x| := by
    have hh := norm_sub_le z (x:ℂ)
    rw [Complex.norm_real,Real.norm_eq_abs] at hh
    linarith
  have hu : 0 ≤ 100*H+|x| := (norm_nonneg _).trans h₅
  have h₆ : ‖z-w‖ ≤ ‖(x:ℂ)-w‖ + (100*H+|x|) := by
    have hh := norm_add_le (z-(x:ℂ)) ((x:ℂ)-w)
    rw [sub_add_sub_cancel] at hh
    linarith
  have h₇ : ‖(x:ℂ)-w‖ ≤ ‖z-w‖ + (100*H+|x|) := by
    have hh := norm_add_le ((x:ℂ)-z) (z-w)
    rw [sub_add_sub_cancel,norm_sub_rev (x:ℂ) z] at hh
    linarith
  unfold M loss
  constructor
  · have hv : max 0 (-log ‖(x:ℂ)-w‖) ≤ max 0 (-log |x-w.re|) :=
      max_le_max (le_refl _) (neg_le_neg (Real.log_le_log h₃ h₂))
    linarith [compare_log h₁ h₄ hu h₆]
  have ht : max 0 (-log ‖z-w‖) ≤ ‖z-w‖⁻¹ := by
    have hh := Real.log_le_self (inv_nonneg.mpr h₁.le)
    rw [Real.log_inv] at hh
    exact max_le (by positivity) hh
  linarith [compare_log h₄ h₁ hu h₇]

def U (S : Multiset ℂ) (x : ℝ) := (S.map (fun w => M x + loss (x-w.re))).sum

lemma U_nn (S : Multiset ℂ) (x : ℝ) : 0 ≤ U S x := by
  apply Multiset.sum_nonneg
  intro t ht
  obtain ⟨w,_,rfl⟩ := Multiset.mem_map.mp ht
  exact add_nonneg (M_nn _) (le_max_left _ _)

lemma N_eval (N : ℂ[X]) (hN : N ≠ 0) (z : ℂ) (hz : z ∉ N.roots) :
    N.eval z ≠ 0 ∧ log ‖N.eval z‖ =
      log ‖N.leadingCoeff‖ + (N.roots.map fun w => log ‖z-w‖).sum := by
  have h : 0 ∉ N.roots.map (fun w => z-w) := by
    intro hh
    obtain ⟨w,hw,he⟩ := Multiset.mem_map.mp hh
    exact hz ((sub_eq_zero.mp he).symm ▸ hw)
  have hn := leadingCoeff_ne_zero.mpr hN
  have hp := Multiset.prod_ne_zero h
  rw [(IsAlgClosed.splits N).eval_eq_prod_roots z]
  refine ⟨mul_ne_zero hn hp,?_⟩
  rw [norm_mul,Real.log_mul (norm_ne_zero_iff.mpr hn) (norm_ne_zero_iff.mpr hp),
    TraceRoots.multilog _ h, Multiset.map_map]
  rfl

lemma N_upper {N : ℂ[X]} {z : ℂ} (hz : ‖z‖ ≤ 100*H) (hn : N.eval z ≠ 0)
    {x : ℝ} (hx : ∀ w ∈ N.roots, x ≠ w.re) :
    N.eval (x:ℂ) ≠ 0 ∧ log ‖N.eval z‖ - log ‖N.eval (x:ℂ)‖ ≤ U N.roots x := by
  have hN : N ≠ 0 := fun e => hn (by rw [e,eval_zero])
  have hne : z ∉ N.roots := fun hm => hn ((mem_roots hN).mp hm)
  have hx' : (x:ℂ) ∉ N.roots := fun hm => hx _ hm rfl
  obtain ⟨he,hh⟩ := N_eval N hN _ hx'
  refine ⟨he,?_⟩
  rw [(N_eval N hN _ hne).2,hh,add_sub_add_left_eq_sub,← Multiset.sum_map_sub]
  exact Multiset.sum_map_le_sum_map _ _ (fun w hw =>
    (root_estimates hz (fun e => hne (e.symm ▸ hw)) (hx w hw)).1)

lemma prod_log (B : Finset P) (z : ℂ) (hr : regular B z) :
    log ‖∏ p ∈ B, aeval z p‖ = ∑ p ∈ B, log ‖aeval z p‖ := by
  rw [norm_prod, Real.log_prod (fun p hp => norm_ne_zero_iff.mpr (hr p hp))]

lemma total_log {N : ℂ[X]} (hN : ∀ z, regular B z →
      N.eval z = G B a z * ∏ p ∈ B, aeval z p) {z : ℂ} (hr : regular B z)
    (hn : N.eval z ≠ 0) :
    log ‖N.eval z‖ = log ‖G B a z‖ + ∑ p ∈ B, log ‖aeval z p‖ := by
  rw [hN z hr] at hn ⊢
  obtain ⟨h₁,h₂⟩ := mul_ne_zero_iff.mp hn
  rw [norm_mul,Real.log_mul (norm_ne_zero_iff.mpr h₁) (norm_ne_zero_iff.mpr h₂),
    prod_log B z hr]

lemma denominator (ho : Ordinary A a b) (hb : B ⊆ A)
    {z : ℂ} (hz : ‖z‖ ≤ 100*H) (hr : regular B z)
    (hcost : (∑ p ∈ B, ∑ w ∈ rootsOf p, ‖z-w‖⁻¹) ≤ (D B:ℝ)+1)
    {x : ℝ} (hx : ∀ p ∈ B, ∀ w ∈ rootsOf p, x ≠ w.re) :
    regular B x ∧ (∑ p ∈ B, log ‖aeval (x:ℂ) p‖) -
        (∑ p ∈ B, log ‖aeval z p‖) ≤ (D B:ℝ)*M x + ((D B:ℝ)+1) := by
  have hx' (p : P) (hp : p ∈ B) : (x:ℂ) ∉ rootsOf p := fun h => hx p hp _ h rfl
  have hz' (p : P) (hp : p ∈ B) : z ∉ rootsOf p := fun h =>
    hr p hp (Polynomial.mem_aroots.mp (by simpa [rootsOf] using h : z ∈ p.aroots ℂ)).2
  have he (p : P) (hp : p ∈ B) :=
    TraceRoots.log_eval (ho.nonzero p (hb hp)) (ho.simple p (hb hp)) _ (hx' p hp)
  refine ⟨fun p hp => (he p hp).1,?_⟩
  have h₁ (p : P) (hp : p ∈ B) :
      log ‖aeval (x:ℂ) p‖ - log ‖aeval z p‖ ≤
        (p.natDegree:ℝ)*M x + ∑ w ∈ rootsOf p, ‖z-w‖⁻¹ := by
    rw [(he p hp).2,(TraceRoots.log_eval (ho.nonzero p (hb hp))
      (ho.simple p (hb hp)) _ (hz' p hp)).2,add_sub_add_left_eq_sub,
      ← Finset.sum_sub_distrib]
    have hu := Finset.sum_le_sum (s:=rootsOf p) (fun w hw =>
      (root_estimates hz (fun e => hz' p hp (e.symm ▸ hw)) (hx p hp w hw)).2)
    rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,
      count_roots (ho.simple p (hb hp))] at hu
    exact hu
  have h₂ := Finset.sum_le_sum h₁
  rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.sum_mul] at h₂
  refine h₂.trans (add_le_add ?_ hcost)
  unfold D
  push_cast
  exact le_rfl

def envelope (B : Finset P) (S : Multiset ℂ) (x : ℝ) :=
  2 + U S x + (D B:ℝ)*M x + ((D B:ℝ)+1)

lemma envelope_nn (B : Finset P) (S : Multiset ℂ) (x : ℝ) : 0 ≤ envelope B S x := by
  have := U_nn S x
  have := M_nn x
  unfold envelope
  positivity

variable {τ : Measure ℝ}

lemma avoid [NullSingletonClass τ] (S : Finset ℂ) :
    ∀ᵐ x : ℝ ∂τ, ∀ w ∈ S, x ≠ w.re := by
  refine (eventually_all_finset S).mpr ?_
  intro w _
  rw [ae_iff]
  simp

lemma majorized [NullSingletonClass τ] (ho : Ordinary A a b) (hb : B ⊆ A) :
    ∃ S : Multiset ℂ, S.card ≤ D B ∧ osc B a b ≤ᵐ[τ] envelope B S := by
  obtain ⟨N,hd,hN⟩ := numerator B a
  obtain ⟨z,hz,hr,hg,hc⟩ := sample ho hb
  have hg' : 0 < ‖G B a z‖ := by linarith
  have hn : N.eval z ≠ 0 := by
    rw [hN z hr]
    exact mul_ne_zero (norm_pos_iff.mp hg') (Finset.prod_ne_zero_iff.mpr hr)
  have hu := total_log hN hr hn
  have hv : -2 ≤ log ‖G B a z‖ := by
    have h₁ := Real.log_le_log (show 0 < (1:ℝ)/2 by norm_num) hg
    rw [one_div,Real.log_inv] at h₁
    linarith [Real.log_le_self (show (0:ℝ) ≤ 2 by norm_num)]
  refine ⟨N.roots,(card_roots' N).trans hd,?_⟩
  have hB : ∀ᵐ x : ℝ ∂τ, ∀ p ∈ B, ∀ w ∈ rootsOf p, x ≠ w.re :=
    (eventually_all_finset B).mpr (fun p _ => avoid _)
  filter_upwards [hB,avoid N.roots.toFinset] with x hx hx'
  obtain ⟨hrx,hdx⟩ := denominator ho hb hz hr hc hx
  obtain ⟨hnx,hux⟩ := N_upper hz hn (x:=x)
    (fun w hw => hx' w (Multiset.mem_toFinset.mpr hw))
  have hh := total_log hN hrx hnx
  unfold osc loss
  rw [← Real.norm_eq_abs,← Complex.norm_real,actual a b x hrx]
  apply max_le (envelope_nn _ _ _)
  unfold envelope
  linarith

lemma osc_meas [NullSingletonClass τ] (ho : Ordinary A a b) (hb : B ⊆ A) :
    AEStronglyMeasurable (osc B a b) τ := by
  have h : Measurable (fun x : ℝ => max 0 (-log ‖G B a x‖)) := by
    unfold G L
    fun_prop
  apply h.aestronglyMeasurable.congr
  filter_upwards [TraceSupport.ae_regular ho] with x hx
  have hr : regular B x := fun p hp => hx p (hb hp)
  unfold osc loss
  rw [← Real.norm_eq_abs,← Complex.norm_real,actual a b x hr]

variable [IsProbabilityMeasure τ] {K : ℝ}

lemma U_int (hpot : BoundedPotential τ K) (hM : Integrable M τ) (S : Multiset ℂ) :
    Integrable (U S) τ ∧ (∫ x, U S x ∂τ) ≤ (S.card:ℝ)*((∫ x, M x ∂τ)+K) := by
  induction S using Multiset.induction_on with
  | empty =>
    have he : U 0 = (fun _ => 0) := by ext x; simp [U]
    rw [he]
    simp
  | cons w S ih =>
    have he : U (w ::ₘ S) = (fun x => M x + loss (x-w.re) + U S x) := by
      ext x
      simp [U]
    rw [he]
    have hi : Integrable (fun x => M x + loss (x-w.re)) τ := hM.add (hpot _).1
    refine ⟨hi.add ih.1,?_⟩
    rw [integral_add hi ih.1,integral_add hM (hpot _).1,Multiset.card_cons]
    push_cast
    linarith [ih.2,(hpot w.re).2]

def bound (τ : Measure ℝ) (K : ℝ) := 4 + 2*(∫ x, M x ∂τ)+K

lemma bound_ge (τ : Measure ℝ) (K : ℝ) : K ≤ bound τ K := by
  unfold bound
  linarith [integral_nonneg (μ:=τ) (f:=M) M_nn]

lemma envelope_int (hpot : BoundedPotential τ K) (hK : 0 ≤ K)
    (hM : Integrable M τ) {S : Multiset ℂ} (hS : S.card ≤ D B) :
    Integrable (envelope B S) τ ∧
      (∫ x, envelope B S x ∂τ) ≤ bound τ K * ((D B:ℝ)+1) := by
  obtain ⟨hu,hu'⟩ := U_int hpot hM S
  have hi : Integrable (fun x => 2 + U S x) τ := (integrable_const _).add hu
  have hj := hM.const_mul (D B:ℝ)
  have hh : Integrable (fun x => 2 + U S x + (D B:ℝ)*M x) τ := hi.add hj
  refine ⟨hh.add (integrable_const _),?_⟩
  unfold envelope bound
  rw [integral_add hh (integrable_const _),integral_add hi hj,
    integral_add (integrable_const _) hu,integral_const_mul,integral_const,integral_const,
    probReal_univ,one_smul,one_smul]
  have hM' := integral_nonneg (μ:=τ) (f:=M) M_nn
  have he : (S.card:ℝ) ≤ (D B:ℝ) := by exact_mod_cast hS
  linarith [mul_le_mul_of_nonneg_right he (add_nonneg hM' hK),Nat.cast_nonneg (α:=ℝ) (D B)]

/-- The complete estimate (18) for all sublists of an ordinary dual. -/
theorem derivative_bound [NullSingletonClass τ] (ho : Ordinary A a b)
    (hpot : BoundedPotential τ K) (hK : 0 ≤ K)
    (hfirst : Integrable (fun x : ℝ => x) τ) : DerivativeBound τ A a b (bound τ K) := by
  have hM : Integrable M τ := (integrable_const _).add hfirst.abs
  intro B hb
  obtain ⟨S,hS,he⟩ := majorized (τ:=τ) ho hb
  obtain ⟨hi,hu⟩ := envelope_int hpot hK hM hS
  have hn : Integrable (osc B a b) τ := by
    refine hi.mono' (osc_meas ho hb) ?_
    filter_upwards [he] with x hx
    rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ osc B a b x from le_max_left _ _)]
    exact hx
  exact ⟨hn,(integral_mono_ae hn hi he).trans hu⟩

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] [NullSingletonClass μ] {E : ℝ}

/-- Strong dual approximation with the standard irreducible normalization,
expressed relative to the first moment of a given probability. -/
def Sharp (μ : Measure ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ (A : Finset P) (a : P → ℝ) (b : ℝ),
    Ordinary A a b ∧ (∀ p ∈ A, 0 < a p) ∧ (∀ p ∈ A, 0 < p.natDegree) ∧
    Separated A ∧ err μ b ≤ ε

def EnergyInput (μ : Measure ℝ) (E : ℝ) : Prop :=
  ∀ (A : Finset P) (a : P → ℝ) (b : ℝ), Ordinary A a b → Separated A →
    NegativeFamily μ E A

theorem quantitative [NullSingletonClass τ] (hm : TraceSupport.Arithmetic μ)
    (hk : GoodPart μ τ K) (hK : 0 ≤ K)
    (hpos : 0 ≤ E) (hneg : EnergyInput μ E) (ho : Ordinary A a b)
    (ha : ∀ p ∈ A, 0 < a p) (hd : ∀ p ∈ A, 0 < p.natDegree) (hsep : Separated A)
    {s : ℝ} (hs : 100000 ≤ s) (hc : TraceSupport.C ≤ s)
    (hE : 1 ≤ s*E) (n : ℕ) (he : err μ b ≤ exp (-2*(s*2^n))) :
    (n:ℝ)*E ≤ 5760*bound τ K*(cost+E) := by
  have hf := (hk.transfer _ hm.first).1
  have hk' : GoodPart μ τ (bound τ K) :=
    ⟨fun z => ⟨(hk.bound z).1,(hk.bound z).2.trans (bound_ge τ K)⟩,hk.transfer⟩
  exact TraceChain.quantitative hm ho ha hd hsep hk' (hK.trans (bound_ge τ K))
    (derivative_bound ho hk.bound hK hf) (hneg A a b ho hsep) hs hc hpos hE n he

/-- Vanishing reduced to strong duality, a bounded-potential subprobability,
and the equal-mass energy inequality for smoothed algebraic roots. -/
theorem vanishing [NullSingletonClass τ] (hm : TraceSupport.Arithmetic μ)
    (hk : GoodPart μ τ K) (hK : 0 ≤ K)
    (hpos : 0 ≤ E) (hneg : EnergyInput μ E) (h : Sharp μ) : E = 0 := by
  have hf := (hk.transfer _ hm.first).1
  have hk' : GoodPart μ τ (bound τ K) :=
    ⟨fun z => ⟨(hk.bound z).1,(hk.bound z).2.trans (bound_ge τ K)⟩,hk.transfer⟩
  apply TraceChain.vanishing hm (hK.trans (bound_ge τ K)) hpos
  intro ε hε
  obtain ⟨A,a,b,ho,ha,hd,hsep,he⟩ := h ε hε
  exact ⟨A,a,b,⟨ho,ha,hd,hsep,hneg A a b ho hsep,
    ⟨τ,inferInstance,inferInstance,hk',derivative_bound ho hk.bound hK hf⟩⟩,he⟩

#print axioms sample
#print axioms derivative_bound
#print axioms quantitative
#print axioms vanishing
end TraceOsc
end

