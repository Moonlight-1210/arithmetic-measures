import TracePoissonUpper
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Algebra.Polynomial

/-!
The only trace-specific external premise of the final summability theorem
is the existence of arbitrarily sharp ordinary finite dual inequalities.
All logarithmic growth and degree bounds are obtained by arcsine averaging.
-/
noncomputable section
open MeasureTheory Real Filter Metric TraceRoots TracePoisson TraceMajorant TraceMajorant.Avg
open scoped ComplexConjugate Classical
namespace TraceArcsine

def arc (u : ℂ) : ℝ := 4+4*u.re

def rootAux (z : ℂ) := Classical.choose <|
  IsAlgClosed.exists_pow_nat_eq ((z-4)^2-16) (show 0 < 2 by decide)
def first (z : ℂ) := (z-4+rootAux z)/4
def second (z : ℂ) := (z-4-rootAux z)/4

lemma fact_arc (u z : ℂ) (hu : ‖u‖ = 1) :
    ((arc u:ℂ)-z)*u = 2*(u-first z)*(u-second z) := by
  have hc : u * conj u = 1 := by rw [Complex.mul_conj',hu]; simp
  have hd : (rootAux z)^2=(z-4)^2-16 := Classical.choose_spec <|
    IsAlgClosed.exists_pow_nat_eq ((z-4)^2-16) (show 0 < 2 by decide)
  unfold arc first second
  push_cast
  rw [Complex.re_eq_add_conj]
  linear_combination 2 * hc + hd / 8

def J (z : ℂ) : ℝ := log 2 + log⁺ ‖first z‖ + log⁺ ‖second z‖
def G (z u : ℂ) : ℝ := log 2 + log ‖u-first z‖ + log ‖u-second z‖

lemma avg_G (z : ℂ) : Avg (G z) (J z) :=
  ((Avg.const _).add ⟨circleIntegrable_log_norm_sub_const _,
    circleAverage_log_norm_sub_const_eq_posLog⟩).add
      ⟨circleIntegrable_log_norm_sub_const _,circleAverage_log_norm_sub_const_eq_posLog⟩

lemma ae_G (z : ℂ) : ∀ᶠ u in onCircle, (arc u:ℂ) ≠ z ∧ G z u = log ‖(arc u:ℂ)-z‖ := by
  filter_upwards [self_mem_codiscreteWithin (sphere (0:ℂ) |(1:ℝ)|),
    compl_singleton_mem_codiscreteWithin (first z),
    compl_singleton_mem_codiscreteWithin (second z)] with u hu h₁ h₂
  have hu' : ‖u‖ = 1 := by simpa [mem_sphere_iff_norm] using hu
  have ha : u-first z ≠ 0 := sub_ne_zero.mpr h₁
  have hb : u-second z ≠ 0 := sub_ne_zero.mpr h₂
  have eq := fact_arc u z hu'
  constructor
  · intro he
    rw [he,sub_self,zero_mul] at eq
    exact (mul_ne_zero (mul_ne_zero two_ne_zero ha) hb) eq.symm
  have hn := congrArg norm eq
  rw [norm_mul,hu',mul_one,norm_mul,norm_mul,show ‖(2:ℂ)‖=2 by norm_num] at hn
  rw [hn,log_mul (mul_ne_zero two_ne_zero (norm_ne_zero_iff.mpr ha))
    (norm_ne_zero_iff.mpr hb),log_mul two_ne_zero (norm_ne_zero_iff.mpr ha)]
  rfl

def polyJ (p : P) := logLead p + ∑ z ∈ rootsOf p, J z
def polyG (p : P) (u : ℂ) := logLead p + ∑ z ∈ rootsOf p, G z u

lemma avg_polyG (p : P) : Avg (polyG p) (polyJ p) :=
  (Avg.const _).add (Avg.sum (F:=G) _ fun z _ => avg_G z)

lemma ae_polyG (p : P) (hp : p ≠ 0) (hn : (p.aroots ℂ).Nodup) :
    ∀ᶠ u in onCircle, Polynomial.aeval (arc u:ℂ) p ≠ 0 ∧
      polyG p u = log ‖Polynomial.aeval (arc u:ℂ) p‖ := by
  filter_upwards [(eventually_all_finset (rootsOf p)).mpr (fun z _ => ae_G z)] with u hu
  have hz : (arc u:ℂ) ∉ rootsOf p := fun h => (hu _ h).1 rfl
  have he := TraceRoots.log_eval hp hn _ hz
  rw [he.2]
  exact ⟨he.1,congrArg (logLead p + ·) (Finset.sum_congr rfl fun z h => (hu z h).2)⟩

structure Ordinary (A : Finset P) (a : P → ℝ) (b : ℝ) : Prop where
  nonzero : ∀ p ∈ A, p ≠ 0
  simple : ∀ p ∈ A, (p.aroots ℂ).Nodup
  nonneg : ∀ p ∈ A, 0 ≤ a p
  base : 0 ≤ b
  linear : ∀ x : ℝ, 0 < x → regular A x → dual A a b x ≤ x

variable {A : Finset P} {a : P → ℝ} {b : ℝ}

lemma budget (h : Ordinary A a b) : b + ∑ p ∈ A, a p * polyJ p ≤ 8 := by
  have hg : Avg (fun u => b + ∑ p ∈ A, a p * polyG p u) (b + ∑ p ∈ A, a p * polyJ p) :=
    (Avg.const b).add (Avg.sum (F:=fun p u => a p * polyG p u) _ fun p _ =>
      (avg_polyG p).scale (a p))
  apply hg.le (Avg.const 8)
  have he : ∀ᶠ u in onCircle, ∀ p ∈ A, Polynomial.aeval (arc u:ℂ) p ≠ 0 ∧
      polyG p u = log ‖Polynomial.aeval (arc u:ℂ) p‖ :=
    (eventually_all_finset A).mpr fun p hi => ae_polyG p (h.nonzero p hi) (h.simple p hi)
  filter_upwards [he, self_mem_codiscreteWithin (sphere (0:ℂ) |(1:ℝ)|), ae_G 0] with u hu hn hz
  have hu' : ‖u‖ = 1 := by simpa [mem_sphere_iff_norm] using hn
  have hb := abs_le.mp ((Complex.abs_re_le_norm u).trans hu'.le)
  have h₀ : arc u ≠ 0 := Complex.ofReal_ne_zero.mp hz.1
  have hp : 0 < arc u := lt_of_le_of_ne (by unfold arc; linarith) (Ne.symm h₀)
  have hm : arc u ≤ 8 := by unfold arc; linarith
  have hl := h.linear _ hp (fun p hi => (hu p hi).1)
  rw [Finset.sum_congr rfl (fun p hi => congrArg (a p * ·) (hu p hi).2)]
  exact hl.trans hm

lemma lead_nonneg {p : P} (hp : p ≠ 0) : 0 ≤ logLead p := by
  apply Real.log_nonneg
  rw [Complex.norm_intCast]
  exact_mod_cast Int.one_le_abs (Polynomial.leadingCoeff_ne_zero.mpr hp)

lemma degree_bound (h : Ordinary A a b) :
    ∑ p ∈ A, (p.natDegree:ℝ)*a p ≤ 8/log 2 := by
  rw [le_div_iff₀ (Real.log_pos (by norm_num)),Finset.sum_mul]
  refine le_trans ?_ (show ∑ p ∈ A, a p * polyJ p ≤ 8 by linarith [budget h, h.base])
  refine Finset.sum_le_sum fun p hp => ?_
  have hlow : ∑ _z ∈ rootsOf p, log 2 ≤ ∑ z ∈ rootsOf p, J z := by
    refine Finset.sum_le_sum fun z _ => ?_
    unfold J
    exact (le_add_of_nonneg_right posLog_nonneg).trans (le_add_of_nonneg_right posLog_nonneg)
  rw [Finset.sum_const,nsmul_eq_mul,count_roots (h.simple p hp)] at hlow
  have he : (p.natDegree:ℝ)*log 2 ≤ polyJ p :=
    hlow.trans (le_add_of_nonneg_left (lead_nonneg (h.nonzero p hp)))
  rw [mul_right_comm, mul_comm _ (a p)]
  exact mul_le_mul_of_nonneg_left he (h.nonneg p hp)


lemma J_upper (z : ℂ) (x : ℝ) (hx : 0 ≤ x) (hne : (x:ℂ) ≠ z) :
    log ‖(x:ℂ)-z‖ ≤ log (1+x)+3*J z := by
  let u := max 1 ‖first z‖
  let v := max 1 ‖second z‖
  have hu : 1 ≤ u := le_max_left _ _
  have hv : 1 ≤ v := le_max_left _ _
  have huv : 1 ≤ u*v := one_le_mul_of_one_le_of_one_le hu hv
  have h₁ : ‖first z‖ ≤ u*v := (le_max_right _ _).trans
    (le_mul_of_one_le_right (by positivity) hv)
  have h₂ : ‖second z‖ ≤ u*v := (le_max_right _ _).trans
    (le_mul_of_one_le_left (by positivity) hu)
  have hn : ‖z‖ ≤ 8*u*v := by
    have he : z = 4 + 2 * (first z + second z) := by unfold first second; ring
    have h := norm_add_le (4:ℂ) (2 * (first z + second z))
    rw [← he, norm_mul, show ‖(2:ℂ)‖=2 by norm_num,show ‖(4:ℂ)‖=4 by norm_num] at h
    linarith [norm_add_le (first z) (second z)]
  have hl : ‖(x:ℂ)-z‖ ≤ (1+x)*(8*u*v) := by
    have hh := norm_sub_le (x:ℂ) z
    rw [Complex.norm_real,norm_of_nonneg hx] at hh
    linarith [mul_le_mul_of_nonneg_left huv hx]
  have hu' : 0 < u := by linarith
  have hv' : 0 < v := by linarith
  have hh := log_le_log (norm_pos_iff.mpr (sub_ne_zero.mpr hne)) hl
  rw [log_mul (by positivity) (by positivity),log_mul (by positivity) hv'.ne',
    log_mul (by positivity) hu'.ne',show (8:ℝ)=2^3 by norm_num,log_pow] at hh
  have h₃ : J z = log 2+log u+log v := by
    unfold J u v
    rw [posLog_eq_log_max_one (norm_nonneg _),posLog_eq_log_max_one (norm_nonneg _)]
  rw [h₃]
  push_cast at hh
  linarith [log_nonneg hu,log_nonneg hv]

lemma logP_upper {p : P} (hp : p ≠ 0) (hn : (p.aroots ℂ).Nodup)
    (x : ℝ) (hx : 0 ≤ x) (he : Polynomial.aeval (x:ℂ) p ≠ 0) :
    log ‖Polynomial.aeval (x:ℂ) p‖ ≤
      (p.natDegree:ℝ)*log (1+x) + 3*polyJ p := by
  have hne : (x:ℂ) ∉ rootsOf p := by
    intro h
    exact he (Polynomial.mem_aroots.mp (by simpa [rootsOf] using h : (x:ℂ) ∈ p.aroots ℂ)).2
  have hs := Finset.sum_le_sum (s:=rootsOf p) fun z hz =>
    J_upper z x hx (fun e => hne (e.symm ▸ hz))
  rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,count_roots hn,← Finset.mul_sum] at hs
  rw [(TraceRoots.log_eval hp hn _ hne).2]
  unfold polyJ
  linarith [lead_nonneg hp]

def M₀ := 24 + 8/log 2

lemma growth (h : Ordinary A a b) (x : ℝ) (hx : 0 ≤ x) (hr : regular A x) :
    dual A a b x ≤ M₀*(1+log (1+x)) := by
  have h₀ : 0 < log 2 := log_pos (by norm_num)
  have h₁ := log_nonneg (show 1 ≤ 1+x by linarith)
  have h₂ : 0 < 8/log 2 := by positivity
  have h₃ := mul_le_mul_of_nonneg_right (degree_bound h) h₁
  have hh (p : P) (hi : p ∈ A) :
      a p * log ‖Polynomial.aeval (x:ℂ) p‖ ≤
        ((p.natDegree:ℝ)*a p)*log (1+x) + 3*(a p*polyJ p) := by
    have hb := logP_upper (h.nonzero p hi) (h.simple p hi) x hx (hr p hi)
    linarith [mul_le_mul_of_nonneg_left hb (h.nonneg p hi)]
  have hu := Finset.sum_le_sum hh
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum] at hu
  unfold dual M₀
  linarith [budget h,h.base]

open scoped Topology in
lemma closed_linear (h : Ordinary A a b) (x : ℝ) (hx : 0 ≤ x) (hr : regular A x) :
    dual A a b x ≤ x := by
  rcases hx.eq_or_lt with e|e
  · subst x
    have hc (p : P) : ContinuousAt (fun t : ℝ => Polynomial.aeval (t:ℂ) p) 0 :=
      (p.continuous_aeval.comp Complex.continuous_ofReal).continuousAt
    have he : ∀ᶠ t : ℝ in 𝓝 0, regular A t :=
      (eventually_all_finset _).mpr (fun p hp => (hc p).eventually_ne (hr p hp))
    have hf : ContinuousAt (fun t : ℝ => dual A a b t) 0 := by
      unfold dual
      apply continuousAt_const.add
      clear he h
      induction A using Finset.induction_on with
      | empty => simp only [Finset.sum_empty]; exact continuousAt_const
      | @insert p A hi ih =>
        simp only [Finset.sum_insert hi]
        exact (continuousAt_const.mul ((hc p).norm.log
          (norm_ne_zero_iff.mpr (hr p (Finset.mem_insert_self _ _))))).add
          (ih (fun q hq => hr q (Finset.mem_insert_of_mem hq)))
    apply le_of_tendsto_of_tendsto hf.continuousWithinAt
      (show Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) from nhdsWithin_le_nhds)
    filter_upwards [eventually_mem_nhdsWithin,he.filter_mono nhdsWithin_le_nhds] with t ht ht'
    exact h.linear t ht ht'
  exact h.linear x e hr

lemma major (h : Ordinary A a b) : Major A a b M₀ := by
  have h₂ : 0 < 8/log 2 := by positivity
  exact ⟨h.nonzero,h.simple,h.nonneg,by unfold M₀; linarith,closed_linear h,growth h⟩


open TraceExceptions

/-- Sharp ordinary dual minorants approach the trace limit L. The simple
root and unit-associate normalization is explicitly part of the input. -/
def Approximates (L : ℝ) : Prop := ∀ t : ℝ, t < L →
    ∃ (A : Finset P) (a : P → ℝ) (b : ℝ), t ≤ b ∧ Ordinary A a b ∧
      ∀ R : P, Target R → ∀ p ∈ A, R ≠ p → ¬ R ∣ p

lemma mean_nn {R : P} (hr : Target R) : 0 ≤ mean R := by
  apply div_nonneg _ (Nat.cast_nonneg _)
  unfold trace
  apply Multiset.sum_nonneg
  intro t ht
  obtain ⟨z,hz,rfl⟩ := Multiset.mem_map.mp ht
  exact (hr.real z hz).2

def term (L H : ℝ) (p : P) : ℝ :=
  (p.natDegree : ℝ) * (L-mean p) / log (H/(L-mean p))

def contribution (L H : ℝ) (p : P) : ℝ :=
  if Target p ∧ mean p < L then term L H p else 0

variable {L H : ℝ}

lemma ratio_bounds {p : P} (hH : L < H) (hp : Target p) (ht : mean p < L) :
    0 < (L-mean p)/H ∧ (L-mean p)/H < 1 := by
  have hm := mean_nn hp
  have hpos : 0 < H := by linarith
  exact ⟨div_pos (by linarith) hpos,(div_lt_one hpos).mpr (by linarith)⟩

lemma contribution_nn (hH : L < H) : 0 ≤ contribution L H := by
  intro p
  unfold contribution
  split_ifs with h
  · have hm := mean_nn h.1
    have h₁ : 0 < L-mean p := by linarith [h.2]
    have h₂ : 0 < log (H/(L-mean p)) := log_pos ((one_lt_div h₁).mpr (by linarith))
    unfold term
    positivity
  · exact le_rfl

open scoped Topology in
lemma finite_bound (h : Approximates L) (hH : L < H)
    (hc : 4*symConst M₀ ≤ H)
    (B : Finset P) (hb : ∀ p ∈ B, Target p ∧ mean p < L) :
    ∑ p ∈ B, term L H p ≤ 64/log 2 := by
  have hev : ∀ᶠ t in 𝓝[<] L, ∀ p ∈ B, (L+mean p)/2 < t := by
    apply (eventually_all_finset _).mpr
    intro p hp
    exact (show ∀ᶠ t in 𝓝 L, (L+mean p)/2 < t from
      Ioi_mem_nhds (show (L+mean p)/2 < L by linarith [(hb p hp).2])).filter_mono
        nhdsWithin_le_nhds
  obtain ⟨t,ht,hleft⟩ := (hev.and eventually_mem_nhdsWithin).exists
  obtain ⟨A,a,b,hb',ho,hsep⟩ := h t hleft
  let δ := fun p => (L-mean p)/4
  let y := fun p => (L-mean p)/H
  have hy (p : P) (hp : p ∈ B) : 0 < y p ∧ y p < 1 :=
    ratio_bounds hH (hb p hp).1 (hb p hp).2
  have hgap (p : P) (hp : p ∈ B) : δ p + symConst M₀*y p ≤ b - mean p := by
    have hm := mean_nn (hb p hp).1
    have hpos : 0 < H := by linarith [(hb p hp).2]
    have hmul := mul_le_mul_of_nonneg_right hc (hy p hp).1.le
    have hr : H * y p = L-mean p := mul_div_cancel₀ _ hpos.ne'
    unfold δ
    linarith [ht p hp]
  have hx := (TraceMajorant.exceptions (major ho) hsep B
    (fun p hp => (hb p hp).1) δ y hy hgap).trans (degree_bound ho)
  have he (p : P) : term L H p =
      4*((p.natDegree:ℝ)*δ p/(2*log (1/y p))) * 2 := by
    unfold term δ y
    rw [one_div,inv_div]
    ring
  simp_rw [he, ← Finset.sum_mul, ← Finset.mul_sum]
  rw [show 64/log 2 = 8*(8/log 2) by ring]
  linarith

/-- The convergent series in (22), with a uniform explicit upper bound. -/
theorem series_bound (h : Approximates L) (hH : L < H)
    (hc : 4*symConst M₀ ≤ H) :
    Summable (contribution L H) ∧ (∑' p : P, contribution L H p) ≤ 64/log 2 := by
  have hf (B : Finset P) : (∑ p ∈ B, contribution L H p) ≤ 64/log 2 := by
    unfold contribution
    rw [← Finset.sum_filter]
    exact finite_bound h hH hc _ (fun _ hi => (Finset.mem_filter.mp hi).2)
  exact ⟨summable_of_sum_le (contribution_nn hH) hf,
    Real.tsum_le_of_sum_le (contribution_nn hH) hf⟩

#print axioms series_bound

#print axioms major

#print axioms budget
#print axioms degree_bound
end TraceArcsine
end
