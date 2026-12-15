import TraceOsc

/-!
Logarithmic small values of rational functions with an arbitrary polynomial
part. The hypotheses on one complex evaluation involve the product of
normalized distances to the poles, counted with multiplicity.
-/
noncomputable section
open Real MeasureTheory Polynomial Filter TraceCover
open scoped Classical
namespace ChebAnchor

variable {ι : Type*} {s : Finset ι} {w : ι → ℂ} {a : ι → ℝ} {G : ℂ[X]}
  {R L : ℝ} {τ : Measure ℝ}

def slope (s : Finset ι) (w : ι → ℂ) (a : ι → ℝ) (G : ℂ[X]) (z : ℂ) :=
  (∑ i ∈ s, (a i : ℂ) / (z - w i)) - G.eval z

def denom (s : Finset ι) (w : ι → ℂ) (z : ℂ) := ∏ i ∈ s, (z - w i)

def Sample (s : Finset ι) (w : ι → ℂ) (a : ι → ℝ) (G : ℂ[X]) (R : ℝ) : Prop :=
  ∃ z : ℂ, ‖z‖ ≤ 2*R ∧ (∀ i ∈ s, z ≠ w i) ∧
    1/(8*R) ≤ ‖slope s w a G z‖ ∧
    -log 16 * s.card ≤ ∑ i ∈ s, log (‖z-w i‖ / max 1 ‖w i‖)

lemma clear_poles (s : Finset ι) (w : ι → ℂ) (a : ι → ℝ) (G : ℂ[X]) :
    ∃ N : ℂ[X], N.natDegree ≤ s.card + G.natDegree ∧
      ∀ z : ℂ, (∀ i ∈ s, z ≠ w i) → N.eval z = slope s w a G z * denom s w z := by
  induction s using Finset.induction_on with
  | empty => exact ⟨-G, by simp, by simp [slope,denom]⟩
  | @insert i s hi ih =>
    obtain ⟨N,hd,he⟩ := ih
    let q : ℂ[X] := ∏ j ∈ s, (X - C (w j))
    have hq : q.natDegree ≤ s.card := by
      refine (natDegree_prod_le _ _).trans ?_
      simp
    refine ⟨(X-C (w i))*N + C (a i:ℂ)*q,?_,?_⟩
    · rw [Finset.card_insert_of_notMem hi]
      apply (natDegree_add_le _ _).trans
      apply max_le
      · apply natDegree_mul_le.trans
        rw [natDegree_X_sub_C]
        omega
      · exact (natDegree_C_mul_le _ _).trans (hq.trans (by omega))
    intro z hz
    have hn := sub_ne_zero.mpr (hz i (Finset.mem_insert_self _ _))
    have hs : ∀ j ∈ s, z ≠ w j := fun j hj => hz j (Finset.mem_insert_of_mem hj)
    simp only [eval_add,eval_mul,eval_sub,eval_X,eval_C,q,eval_prod,he z hs,
      slope,denom,Finset.sum_insert hi,Finset.prod_insert hi]
    field_simp
    ring

lemma log_id {N : ℂ[X]} {z : ℂ}
    (he : N.eval z = slope s w a G z * denom s w z) (hn : N.eval z ≠ 0) :
    slope s w a G z ≠ 0 ∧
    log ‖N.eval z‖ = log ‖slope s w a G z‖ + ∑ i ∈ s, log ‖z-w i‖ := by
  rw [he,denom] at hn ⊢
  obtain ⟨h₁,h₂⟩ := mul_ne_zero_iff.mp hn
  refine ⟨h₁,?_⟩
  rw [norm_mul,log_mul (norm_ne_zero_iff.mpr h₁) (norm_ne_zero_iff.mpr h₂),
    norm_prod,log_prod (fun i hi => norm_ne_zero_iff.mpr (Finset.prod_ne_zero_iff.mp h₂ i hi))]

lemma denom_cost {x : ℝ} {z : ℂ} (hx : |x| ≤ R)
    (hx' : ∀ i ∈ s, (x:ℂ) ≠ w i) (hz' : ∀ i ∈ s, z ≠ w i)
    (hu : -log 16 * s.card ≤ ∑ i ∈ s, log (‖z-w i‖ / max 1 ‖w i‖)) :
    (∑ i ∈ s, log ‖(x:ℂ)-w i‖) - (∑ i ∈ s, log ‖z-w i‖) ≤
      s.card * (R+1+log 16) := by
  have h (i) (hi : i ∈ s) :
      log ‖(x:ℂ)-w i‖ - log ‖z-w i‖ ≤
        R+1 - log (‖z-w i‖ / max 1 ‖w i‖) := by
    have hp : 0 < max 1 ‖w i‖ := by positivity
    have hx₀ := norm_pos_iff.mpr (sub_ne_zero.mpr (hx' i hi))
    have hz₀ := norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hz' i hi))
    have hk : ‖(x:ℂ)-w i‖ / max 1 ‖w i‖ ≤ R+1 := by
      rw [div_le_iff₀ hp,add_mul,one_mul]
      have hv := norm_sub_le (x:ℂ) (w i)
      rw [Complex.norm_real,Real.norm_eq_abs] at hv
      linarith [le_max_right (1:ℝ) ‖w i‖,le_mul_of_one_le_right
        ((abs_nonneg _).trans hx) (le_max_left (1:ℝ) ‖w i‖)]
    have hv := (log_le_self (div_nonneg hx₀.le hp.le)).trans hk
    rw [log_div hx₀.ne' hp.ne'] at hv
    rw [log_div hz₀ hp.ne']
    linarith
  have hh := Finset.sum_le_sum h
  rw [Finset.sum_sub_distrib,Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul] at hh
  linarith

def error (R : ℝ) (S : Multiset ℂ) (x : ℝ) :=
  (S.map fun u => 1+3*R + loss (x-u.re)).sum

lemma error_nonneg (hR : 1 ≤ R) (S : Multiset ℂ) (x : ℝ) : 0 ≤ error R S x := by
  apply Multiset.sum_nonneg
  intro t ht
  obtain ⟨u,_,rfl⟩ := Multiset.mem_map.mp ht
  exact add_nonneg (by linarith) (le_max_left _ _)

lemma compare {N : ℂ[X]} {z : ℂ} {x : ℝ} (hx : |x| ≤ R)
    (hz : ‖z‖ ≤ 2*R) (hn : N.eval z ≠ 0) (hv : ∀ u ∈ N.roots, x ≠ u.re) :
    N.eval (x:ℂ) ≠ 0 ∧
      log ‖N.eval z‖ - log ‖N.eval (x:ℂ)‖ ≤ error R N.roots x := by
  have hN : N ≠ 0 := fun e => hn (by rw [e,eval_zero])
  have hne : z ∉ N.roots := fun hm => hn ((mem_roots hN).mp hm)
  have hx' : (x:ℂ) ∉ N.roots := fun hm => hv _ hm rfl
  obtain ⟨he,hh⟩ := TraceOsc.N_eval N hN _ hx'
  refine ⟨he,?_⟩
  rw [(TraceOsc.N_eval N hN _ hne).2,hh,add_sub_add_left_eq_sub,← Multiset.sum_map_sub]
  refine Multiset.sum_map_le_sum_map _ _ ?_
  intro u hu
  have h₁ : 0 < ‖z-u‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (fun e => hne (e.symm ▸ hu)))
  have h₂ : |x-u.re| ≤ ‖(x:ℂ)-u‖ := Complex.abs_re_le_norm ((x:ℂ)-u)
  have h₃ := abs_pos.mpr (sub_ne_zero.mpr (hv u hu))
  have h₄ : ‖z-u‖ ≤ ‖(x:ℂ)-u‖ + 3*R := by
    have ha := norm_add_le (z-(x:ℂ)) ((x:ℂ)-u)
    rw [sub_add_sub_cancel] at ha
    have hb := norm_sub_le z (x:ℂ)
    rw [Complex.norm_real,Real.norm_eq_abs] at hb
    linarith
  exact (TraceOsc.compare_log h₁ (h₃.trans_le h₂) (by linarith [abs_nonneg x]) h₄).trans
    (add_le_add_right (max_le_max le_rfl (neg_le_neg (log_le_log h₃ h₂))) _)


def budget (R L : ℝ) := 8*R + (R+1+log 16) + (1+3*R+L)

def penalty (s : Finset ι) (w : ι → ℂ) (a : ι → ℝ) (G : ℂ[X]) (x : ℝ) :=
  max 0 (-log ‖slope s w a G x‖)

lemma budget_ge (hR : 1 ≤ R) (L : ℝ) : L ≤ budget R L := by
  unfold budget
  linarith [log_nonneg (show (1:ℝ) ≤ 16 by norm_num)]

variable [IsProbabilityMeasure τ]

lemma error_int (hpot : BoundedPotential τ L) (R : ℝ) (S : Multiset ℂ) :
    Integrable (error R S) τ ∧
    (∫ x, error R S x ∂τ) ≤ (S.card:ℝ)*(1+3*R+L) := by
  induction S using Multiset.induction_on with
  | empty =>
    have he : error R 0 = fun _ => 0 := by ext; simp [error]
    simp [he]
  | cons u S ih =>
    have he : error R (u ::ₘ S) = fun x => 1+3*R + loss (x-u.re) + error R S x := by
      ext; simp [error]
    have hi : Integrable (fun x => 1+3*R + loss (x-u.re)) τ :=
      (integrable_const _).add (hpot _).1
    rw [he]
    refine ⟨hi.add ih.1,?_⟩
    rw [integral_add hi ih.1,integral_add (integrable_const _) (hpot _).1,
      integral_const,probReal_univ,one_smul,Multiset.card_cons]
    push_cast
    linarith [ih.2,(hpot u.re).2]

variable [NullSingletonClass τ]

omit [IsProbabilityMeasure τ] in
lemma majorant (hR : 1 ≤ R) (hτ : ∀ᵐ x ∂τ, |x| ≤ R)
    (hs : Sample s w a G R) :
    ∃ S : Multiset ℂ, S.card ≤ s.card + G.natDegree ∧
      ∀ᵐ x : ℝ ∂τ, slope s w a G x ≠ 0 ∧
        penalty s w a G x ≤ 8*R + s.card*(R+1+log 16) + error R S x := by
  obtain ⟨z,hz,hz',hg,hu⟩ := hs
  obtain ⟨N,hd,he⟩ := clear_poles s w a G
  have hp : 0 < 8*R := by linarith
  have hg' := (one_div_pos.mpr hp).trans_le hg
  have hn : N.eval z ≠ 0 := by
    rw [he z hz']
    exact mul_ne_zero (norm_pos_iff.mp hg') (Finset.prod_ne_zero_iff.mpr
      (fun i hi => sub_ne_zero.mpr (hz' i hi)))
  have hl := log_le_log (one_div_pos.mpr hp) hg
  rw [one_div,log_inv] at hl
  have ha := (log_id (he z hz') hn).2
  refine ⟨N.roots,(card_roots' _).trans hd,?_⟩
  filter_upwards [hτ,TraceOsc.avoid (s.image w),TraceOsc.avoid N.roots.toFinset] with x hx hw hv
  have hx' : ∀ i ∈ s, (x:ℂ) ≠ w i := by
    intro i hi e
    exact hw _ (Finset.mem_image_of_mem w hi) (by rw [← e]; rfl)
  have hc := denom_cost hx hx' hz' hu
  obtain ⟨hnx,hv'⟩ := compare hx hz hn (fun u hu => hv u (Multiset.mem_toFinset.mpr hu))
  obtain ⟨hxg,hb⟩ := log_id (he x hx') hnx
  refine ⟨hxg,max_le ?_ ?_⟩
  · have hlog := log_nonneg (show (1:ℝ) ≤ 16 by norm_num)
    have := error_nonneg hR N.roots x
    have hR' : 0 < R := by linarith
    positivity
  · linarith [log_le_self hp.le]

/-- A single evaluation gives a uniform degree-linear logarithmic bound.
No restriction on the coefficients of the polynomial part is needed. -/
theorem bound (hR : 1 ≤ R) (hτ : ∀ᵐ x ∂τ, |x| ≤ R)
    (hpot : BoundedPotential τ L) (hL : 0 ≤ L) (hs : Sample s w a G R) :
    (∀ᵐ x : ℝ ∂τ, slope s w a G x ≠ 0) ∧ Integrable (penalty s w a G) τ ∧
      (∫ x, penalty s w a G x ∂τ) ≤ budget R L * ((s.card:ℝ) + G.natDegree + 1) := by
  obtain ⟨S,hS,he⟩ := majorant hR hτ hs
  obtain ⟨hi,hu⟩ := error_int hpot R S
  let b := 8*R + s.card*(R+1+log 16)
  have hmaj : Integrable (fun x => b + error R S x) τ := (integrable_const _).add hi
  have hm : Measurable (penalty s w a G) := by unfold penalty slope; fun_prop
  have hint : Integrable (penalty s w a G) τ := by
    refine hmaj.mono' hm.aestronglyMeasurable ?_
    filter_upwards [he] with x hx
    rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ penalty s w a G x from le_max_left _ _)]
    exact hx.2
  refine ⟨he.mono (fun _ h => h.1),hint,?_⟩
  apply (integral_mono_ae hint hmaj (he.mono (fun _ h => h.2))).trans
  rw [integral_add (integrable_const _) hi,integral_const,probReal_univ,one_smul]
  have hc : (S.card:ℝ) ≤ (s.card:ℝ)+G.natDegree := by exact_mod_cast hS
  have hR' : 0 < R := by linarith
  have hlog := log_nonneg (show (1:ℝ) ≤ 16 by norm_num)
  have hv := mul_le_mul_of_nonneg_right hc (show 0 ≤ 1+3*R+L by positivity)
  unfold b budget
  linarith [show 0 ≤ 8*R*((s.card:ℝ)+G.natDegree) by positivity,
    show 0 ≤ (R+1+log 16)*(G.natDegree+1:ℝ) by positivity]

#print axioms clear_poles
#print axioms majorant
#print axioms bound
end ChebAnchor
end
