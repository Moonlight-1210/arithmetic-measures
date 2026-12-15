import TraceBridge
import TraceCover
import TraceBudget
import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-!
Assembly of the finite scale test. Inputs not verified here are listed in
the definitions NegativeFamily, GoodPart, and DerivativeBound. The last
theorem also needs arbitrarily sharp normalized ordinary dual inequalities.
-/
noncomputable section
open MeasureTheory Real Filter TraceRoots TraceMajorant TraceArcsine TraceBridge
open TraceCover Polynomial
open scoped Classical
namespace TraceChain

variable {A B : Finset P} {a : P → ℝ} {b E s K : ℝ}

def Q (p : P) := p.map (algebraMap ℤ ℝ)
def D (A : Finset P) := ∑ p ∈ A, p.natDegree
def d (p : P) : ℝ := p.natDegree

lemma Q_ne {p : P} (hp : p ≠ 0) : Q p ≠ 0 :=
  (Polynomial.map_ne_zero_iff (show Function.Injective (algebraMap ℤ ℝ) from
    Int.cast_injective)).mpr hp

lemma real_aeval (p : P) (x : ℝ) :
    ‖aeval (x:ℂ) p‖ = |(Q p).eval x| := by
  have he : (((Q p).eval x : ℝ) : ℂ) = aeval (x:ℂ) p := by
    change Complex.ofRealHom (eval x (Q p)) = _
    rw [← Polynomial.eval₂_at_apply,← eval_map,Q,Polynomial.map_map,aeval_def,eval_map]
    have hh : Complex.ofRealHom.comp (algebraMap ℤ ℝ) = algebraMap ℤ ℂ :=
      Subsingleton.elim _ _
    rw [hh]
    rfl
  rw [← he,Complex.norm_real,Real.norm_eq_abs]

lemma proper (A : Finset P) (a : P → ℝ) (hne : ∀ i ∈ A, i ≠ 0) :
    ∃ p q : ℝ[X], p.degree < q.degree ∧ q.natDegree ≤ D A ∧
      ∀ x : ℝ, q.eval x ≠ 0 → HasDerivAt
        (fun y => ∑ i ∈ A, a i * Real.log |(Q i).eval y|) (p.eval x/q.eval x) x := by
  induction A using Finset.induction_on with
  | empty =>
    refine ⟨0,1,by simp,by simp,?_⟩
    intro x _
    simp
    exact hasDerivAt_const _ _
  | @insert i A hi ih =>
    have hQi := Q_ne (hne i (Finset.mem_insert_self _ _))
    obtain ⟨p,q,hdeg,hD,hpq⟩ := ih (fun j hj => hne j (Finset.mem_insert_of_mem hj))
    have hq : q.degree ≠ ⊥ := ne_bot_of_gt hdeg
    have h₁ : (C (a i) * derivative (Q i)).degree < (Q i).degree := by
      by_cases ha : a i = 0
      · rw [ha,map_zero,zero_mul,degree_zero]
        exact bot_lt_iff_ne_bot.mpr (degree_ne_bot.mpr hQi)
      rw [degree_C_mul ha]
      exact degree_derivative_lt hQi
    refine ⟨C (a i) * derivative (Q i) * q + Q i*p, Q i*q, ?_, ?_, ?_⟩
    · apply (degree_add_le _ _).trans_lt
      rw [degree_mul (p:=C (a i)*derivative (Q i)) (q:=q),
        degree_mul (p:=Q i) (q:=p),degree_mul (p:=Q i) (q:=q)]
      exact max_lt (WithBot.add_lt_add_right hq h₁)
        (WithBot.add_lt_add_left (degree_ne_bot.mpr hQi) hdeg)
    · rw [natDegree_mul hQi (degree_ne_bot.mp hq),D,Finset.sum_insert hi]
      exact Nat.add_le_add Polynomial.natDegree_map_le hD
    intro x hx
    rw [eval_mul] at hx
    obtain ⟨hi',hq'⟩ := mul_ne_zero_iff.mp hx
    have h := ((((Q i).hasDerivAt x).log hi').const_mul (a i)).add (hpq x hq')
    simp only [Finset.sum_insert hi, Real.log_abs, eval_mul, eval_add, eval_C] at h ⊢
    convert h using 1 <;> first | rfl | field_simp

theorem rational (A : Finset P) (a : P → ℝ) (b : ℝ) (hne : ∀ i ∈ A, i ≠ 0) :
    ∃ p q : ℝ[X], p ≠ 0 ∧ q ≠ 0 ∧ p.natDegree ≤ D A ∧ q.natDegree ≤ D A ∧
      ∀ x : ℝ, q.eval x ≠ 0 → HasDerivAt (slack A a b) (ratio p q x) x := by
  obtain ⟨p,q,hd,hD,h⟩ := proper A a hne
  have hq : q ≠ 0 := degree_ne_bot.mp (ne_bot_of_gt hd)
  have hn : q-p ≠ 0 := sub_ne_zero.mpr (fun e => hd.ne (congrArg degree e.symm))
  have he : (q-p).natDegree = q.natDegree := by
    have hh := degree_sub_eq_left_of_degree_lt hd
    rw [degree_eq_natDegree hn,degree_eq_natDegree hq] at hh
    exact WithBot.coe_eq_coe.mp hh
  refine ⟨q-p,q,hn,hq,he ▸ hD,hD,?_⟩
  intro x hx
  have hh := (hasDerivAt_id' x).sub ((h x hx).const_add b)
  have hr : ratio (q-p) q x = 1 - p.eval x/q.eval x := by
    rw [ratio,eval_sub,sub_div,div_self hx]
  rw [hr]
  unfold slack dual
  simp_rw [real_aeval]
  exact hh

def osc (A : Finset P) (a : P → ℝ) (b x : ℝ) :=
  loss (deriv (slack A a b) x)

variable {μ τ : Measure ℝ} [IsProbabilityMeasure μ] [NullSingletonClass μ]
  [IsProbabilityMeasure τ] [NullSingletonClass τ]

structure GoodPart (μ τ : Measure ℝ) (K : ℝ) : Prop where
  bound : BoundedPotential τ K
  transfer : ∀ f : ℝ → ℝ, Integrable f μ → Integrable f τ ∧
    (∫ x : ℝ, |f x| ∂τ) ≤ 2 * ∫ x : ℝ, |f x| ∂μ

def DerivativeBound (τ : Measure ℝ) (A : Finset P) (a : P → ℝ) (b K : ℝ) : Prop :=
  ∀ B ⊆ A, Integrable (osc B a b) τ ∧
    (∫ x : ℝ, osc B a b x ∂τ) ≤ K * ((D B:ℝ)+1)

def NegativeFamily (μ : Measure ℝ) (E : ℝ) (A : Finset P) : Prop :=
  ∀ B ⊆ A, ∀ w Y : P → ℝ, (∀ p ∈ B, 0 ≤ w p) → (∀ p ∈ B, 0 < Y p) →
    Negative μ E B w Y

omit [NullSingletonClass μ] in
lemma degree_cut (hm : TraceSupport.Arithmetic μ) (ho : Ordinary A a b) (hb : B ⊆ A)
    (hk : GoodPart μ τ K) (hK : 0 ≤ K) (hl : DerivativeBound τ A a b K)
    (hs : 8 ≤ s) (hf : 2*(∫ x : ℝ, |slack B a b x| ∂μ) ≤ (scale s)^2/4) :
    s ≤ 40*K*((D B:ℝ)+1) := by
  obtain ⟨p,q,hp,hq,hd,hd',h⟩ := rational B a b (fun i hi => ho.nonzero i (hb hi))
  have he : osc B a b =ᵐ[τ] (fun x => loss (ratio p q x)) := by
    have hn : ∀ᵐ x : ℝ ∂τ, x ∉ q.roots.toFinset := by
      rw [ae_iff]
      simp only [not_not]
      exact q.roots.toFinset.finite_toSet.measure_zero τ
    filter_upwards [hn] with x hx
    have hu : q.eval x ≠ 0 := fun eq => hx (Multiset.mem_toFinset.mpr ((mem_roots hq).mpr eq))
    rw [osc,(h x hu).deriv]
  obtain ⟨hi,hl'⟩ := hl B hb
  obtain ⟨hfi,hft⟩ := hk.transfer (slack B a b) (slack_sub hm ho hb).1
  apply degree_cost hd hd' hp hq hs hK hk.bound h hfi (hft.trans hf) (hi.congr he)
  rw [← integral_congr_ae he]
  exact hl'

lemma exp_margin (hs : 100000 ≤ s) : 216*s^3 ≤ exp (s/2) := by
  have hs' : 0 ≤ s := by linarith
  have hh := Real.pow_div_factorial_le_exp (s/2) (by positivity) 4
  norm_num at hh
  linarith [mul_le_mul_of_nonneg_right hs (pow_nonneg hs' 3),pow_nonneg hs' 3]

lemma small_margin {e M c X : ℝ} (hs : 100000 ≤ s)
    (hcs : c ≤ s) (hE : 1 ≤ s*E) (he : e ≤ exp (-s)) (hm : 0 ≤ M)
    (hme : M*E ≤ 2*(c+s)*exp (-s) + 2*e)
    (hx : X ≤ e+(4*s*M+2*c*exp (-s))) :
    2*X ≤ (scale s)^2/4 := by
  have hs' : 0 < s := by linarith
  have hv : M ≤ 6*s^2*exp (-s) := by
    have hu : M*E ≤ 6*s*exp (-s) := by
      linarith [mul_le_mul_of_nonneg_right hcs (exp_pos (-s)).le,
        mul_le_mul_of_nonneg_right hs (exp_pos (-s)).le,exp_pos (-s)]
    linarith [mul_le_mul_of_nonneg_left hu hs'.le,mul_le_mul_of_nonneg_left hE hm]
  have hu : 2*X ≤ 54*s^3*exp (-s) := by
    have ht : s ≤ s^3 := by
      have ht' : s ≤ s^2 := by nlinarith
      linarith [mul_le_mul_of_nonneg_left ht' hs'.le]
    linarith [mul_le_mul_of_nonneg_left hv hs'.le,
      mul_le_mul_of_nonneg_right (hcs.trans ht) (exp_pos (-s)).le,
      mul_le_mul_of_nonneg_right (show 1 ≤ s^3 by linarith) (exp_pos (-s)).le]
  have hr := mul_le_mul_of_nonneg_right (exp_margin hs) (exp_pos (-s)).le
  rw [← Real.exp_add] at hr
  rw [scale,sq,← Real.exp_add,show -(s/4) + -(s/4) = s/2 + -s by ring]
  linarith

def keep (A : Finset P) (a : P → ℝ) (s : ℝ) := A.filter (fun p => t a p ≤ s)

lemma keep_sub (A : Finset P) (a : P → ℝ) (s : ℝ) : keep A a s ⊆ A :=
  Finset.filter_subset _ _

lemma omitted_small (ha : ∀ p ∈ A, 0 < a p) (hs : 0 ≤ s)
    (p : P) (hp : p ∈ A \ keep A a s) : a p ≤ exp (-s) := by
  obtain ⟨hi,hout⟩ := Finset.mem_sdiff.mp hp
  have hp' := ha p hi
  have ht : s < t a p := not_le.mp (fun he => hout (Finset.mem_filter.mpr ⟨hi,he⟩))
  rw [t,Real.posLog_eq_log_max_one (by positivity)] at ht
  have hm : 1 < 1/a p := by
    by_contra! h
    rw [max_eq_left h,Real.log_one] at ht
    linarith
  rw [max_eq_right hm.le,one_div,Real.log_inv] at ht
  rw [← Real.exp_log hp',Real.exp_le_exp]
  linarith

omit [IsProbabilityMeasure μ] [NullSingletonClass μ] in
lemma retained_error {R : ℝ} (ha : ∀ p ∈ A, 0 < a p)
    (he : err μ b ≤ exp (-2*R)) (p : P) (hp : p ∈ keep A a R) :
    err μ b ≤ (a p)^2 := by
  obtain ⟨hi,ht⟩ := Finset.mem_filter.mp hp
  have hu := pow_le_pow_left₀ (exp_pos _).le (t_scale (ha p hi)) 2
  rw [sq,← Real.exp_add] at hu
  exact he.trans ((Real.exp_le_exp.mpr (by linarith)).trans hu)

theorem scale_cost (hm : TraceSupport.Arithmetic μ) (ho : Ordinary A a b)
    (ha : ∀ p ∈ A, 0 < a p) (hsep : Separated A)
    (hk : GoodPart μ τ K) (hK : 0 ≤ K) (hl : DerivativeBound τ A a b K)
    (hn : NegativeFamily μ E A) (hs : 100000 ≤ s) (hc : TraceSupport.C ≤ s)
    (hE : 1 ≤ s*E) (he : err μ b ≤ exp (-s)) :
    s ≤ 40*K*((D (keep A a s):ℝ)+1) := by
  let B := A \ keep A a s
  have hb : B ⊆ A := Finset.sdiff_subset
  have hnn (p : P) (hp : p ∈ B) : 0 ≤ a p := ho.nonneg p (hb hp)
  have hneg := hn B hb a (fun _ => exp (-s)) hnn (fun _ _ => exp_pos _)
  have hpos : 0 ≤ s := by linarith
  have ht := tail_energy hm ho hsep hb hpos (omitted_small ha hpos) hneg
  have hu := tail_L1 hm ho hb hpos
  have hmass : 0 ≤ mass B a :=
    Finset.sum_nonneg (fun p hp => mul_nonneg (hnn p hp) (Nat.cast_nonneg _))
  have hsmall := small_margin hs hc hE he hmass ht hu
  have hsub : A \ B = keep A a s := Finset.sdiff_sdiff_eq_self (keep_sub A a s)
  rw [hsub] at hsmall
  exact degree_cut hm ho (keep_sub A a s) hk hK hl (by linarith) hsmall


def t' (a : P → ℝ) (p : P) := 4*t a p+2

lemma d_nonneg (p : P) : 0 ≤ d p := Nat.cast_nonneg _

lemma size_le {R : ℝ} (a : P → ℝ) (A : Finset P) (hs : 1 ≤ s) (hR : s ≤ R) :
    (D (keep A a s) : ℝ) ≤ LogBudget.size (keep A a R) (t' a) d (6*s) := by
  have he : (D (keep A a s):ℝ) = ∑ p ∈ keep A a s, d p := by
    unfold D d
    push_cast
    rfl
  rw [he,LogBudget.size,← Finset.sum_filter]
  apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun p _ _ => d_nonneg p)
  intro p hp
  obtain ⟨hi,ht⟩ := Finset.mem_filter.mp hp
  exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hi,ht.trans hR⟩,
    by unfold t'; linarith⟩

def cost := 2*((1+TraceSupport.C)*(8/log 2))+1

/-- One inequality at precision exp(−2s·2^n) suffices to pay for n
scales simultaneously. The arguments E and K are the energy and a uniform
constant controlling the retained derivatives on the good probability τ. -/
theorem quantitative (hm : TraceSupport.Arithmetic μ) (ho : Ordinary A a b)
    (ha : ∀ p ∈ A, 0 < a p) (hd : ∀ p ∈ A, 0 < p.natDegree) (hsep : Separated A)
    (hk : GoodPart μ τ K) (hK : 0 ≤ K) (hl : DerivativeBound τ A a b K)
    (hn : NegativeFamily μ E A) (hs : 100000 ≤ s) (hc : TraceSupport.C ≤ s)
    (hpos : 0 ≤ E) (hE : 1 ≤ s*E) (n : ℕ)
    (he : err μ b ≤ exp (-2*(s*2^n))) :
    (n:ℝ)*E ≤ 5760*K*(cost+E) := by
  let R := s*2^n
  let B := keep A a R
  have hb : B ⊆ A := keep_sub _ _ _
  have hw : LogBudget.weight B (t' a) d * E ≤ cost := by
    have hneg := hn B hb (W a) (Y a) (fun p _ => (W_bounds a p).1.le) (fun _ _ => exp_pos _)
    exact retained_energy hm ho hsep hb (fun p hp => hd p (hb hp))
      (fun p hp => ha p (hb hp)) (retained_error ha he) hneg
  have hs' : 0 ≤ s := by linarith
  have hv (j : ℕ) (hj : j ∈ Finset.range n) : LogBudget.Visible
      (6*s*2^j) (LogBudget.size B (t' a) d (6*s*2^j)) (240*K) := by
    left
    have h₁ : s ≤ s*2^j := le_mul_of_one_le_right hs' (one_le_pow₀ (by norm_num))
    have h₂ : s*2^j ≤ R := mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (by norm_num) (Finset.mem_range.mp hj).le) hs'
    have h₃ : err μ b ≤ exp (-(s*2^j)) :=
      he.trans (Real.exp_le_exp.mpr (show -2*R ≤ -(s*2^j) by linarith))
    have h₄ := scale_cost hm ho ha hsep hk hK hl hn (show 100000 ≤ s*2^j by linarith)
      (hc.trans h₁) (hE.trans (mul_le_mul_of_nonneg_right h₁ hpos)) h₃
    have h₅ := mul_le_mul_of_nonneg_left (size_le a A (show 1 ≤ s*2^j by linarith) h₂) hK
    rw [mul_assoc]
    unfold B
    linarith
  have ht (p : P) (_hp : p ∈ B) : 0 < t' a p := by unfold t'; linarith [t_nonneg a p]
  have hn' := LogBudget.dyadic B (t' a) d ht (fun p _ => d_nonneg p)
    n (6*s) (240*K) (by linarith) (by positivity) hv
  linarith [mul_le_mul_of_nonneg_right hn' hpos,mul_le_mul_of_nonneg_left hw hK]

/-- Precision-independent data for a sequence of normalized finite duals.
The potential inequalities and non-atomicity are supplied externally. -/
structure Admissible (μ : Measure ℝ) (E K : ℝ) (A : Finset P) (a : P → ℝ) (b : ℝ) : Prop where
  ordinary : Ordinary A a b
  positive : ∀ p ∈ A, 0 < a p
  degree : ∀ p ∈ A, 0 < p.natDegree
  sep : Separated A
  neg : NegativeFamily μ E A
  part : ∃ τ : Measure ℝ, IsProbabilityMeasure τ ∧ NullSingletonClass τ ∧
    GoodPart μ τ K ∧ DerivativeBound τ A a b K

/-- Conditional vanishing at a sharp minimum. All non-elementary input
appears in Admissible. The precision varies while E and K are fixed. -/
theorem vanishing (hm : TraceSupport.Arithmetic μ) (hK : 0 ≤ K) (hpos : 0 ≤ E)
    (h : ∀ ε : ℝ, 0 < ε → ∃ A a b, Admissible μ E K A a b ∧ err μ b ≤ ε) : E = 0 := by
  by_contra hne
  have hE : 0 < E := lt_of_le_of_ne hpos (Ne.symm hne)
  let s := max (max 100000 TraceSupport.C) (1/E)
  have hs₁ : 100000 ≤ s := (le_max_left _ _).trans (le_max_left _ _)
  have hs₂ : TraceSupport.C ≤ s := (le_max_right _ _).trans (le_max_left _ _)
  have hs₃ : 1 ≤ s*E := (div_le_iff₀ hE).mp (le_max_right _ _)
  obtain ⟨n,hn⟩ := exists_nat_gt (5760*K*(cost+E)/E)
  obtain ⟨A,a,b,hd,he⟩ := h (exp (-2*(s*2^n))) (exp_pos _)
  obtain ⟨τ,ht₁,ht₂,hg,hb⟩ := hd.part
  exact (not_lt_of_ge (quantitative hm hd.ordinary hd.positive hd.degree hd.sep
    hg hK hb hd.neg hs₁ hs₂ hpos hs₃ n he)) ((div_lt_iff₀ hE).mp hn)

#print axioms vanishing
#print axioms quantitative
#print axioms scale_cost
#print axioms rational
end TraceChain
end

