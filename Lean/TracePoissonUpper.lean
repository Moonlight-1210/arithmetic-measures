import TraceFull
import Mathlib.Tactic.LinearCombination

/-!
Upper bound for the same Cayley-transformed finite sum used in TraceFull.
All exceptional sets are removed using the codiscrete filter on the circle.
-/
noncomputable section
open MeasureTheory Real Filter Metric TraceRoots TracePoisson
open scoped ComplexConjugate Classical
namespace TraceMajorant

def Avg (f : ℂ → ℝ) (a : ℝ) : Prop :=
  CircleIntegrable f 0 1 ∧ circleAverage f 0 1 = a

namespace Avg
variable {f g : ℂ → ℝ} {a b : ℝ}
lemma const (a : ℝ) : Avg (fun _ => a) a :=
  ⟨circleIntegrable_const _ _ _, circleAverage_const _ _ _⟩
lemma add (hf : Avg f a) (hg : Avg g b) : Avg (fun u => f u + g u) (a+b) :=
  ⟨hf.1.add hg.1, by rw [circleAverage_fun_add hf.1 hg.1,hf.2,hg.2]⟩
lemma scale (hf : Avg f a) (c : ℝ) : Avg (fun u => c*f u) (c*a) := by
  change Avg (fun u => c • f u) (c • a)
  exact ⟨hf.1.const_smul (a:=c), by rw [circleAverage_fun_smul,hf.2]⟩
lemma sum {ι : Type*} (s : Finset ι) {F : ι → ℂ → ℝ} {A : ι → ℝ}
    (h : ∀ i ∈ s, Avg (F i) (A i)) :
    Avg (fun u => ∑ i ∈ s, F i u) (∑ i ∈ s, A i) := by
  have hi : ∀ i ∈ s, CircleIntegrable (F i) 0 1 := fun i hi => (h i hi).1
  refine ⟨?_, ?_⟩
  · simpa only [← Finset.sum_apply] using CircleIntegrable.sum s hi
  · rw [circleAverage_fun_sum hi]
    exact Finset.sum_congr rfl fun i hi => (h i hi).2

abbrev onCircle := codiscreteWithin (sphere (0:ℂ) |(1:ℝ)|)

lemma le (hf : Avg f a) (hg : Avg g b) (h : ∀ᶠ u in onCircle, f u ≤ g u) : a ≤ b := by
  let f' (u : ℂ) := min (f u) (g u)
  have he : f =ᶠ[onCircle] f' := h.mono fun _ hu => (min_eq_left hu).symm
  rw [← hf.2, ← hg.2, circleAverage_congr_codiscreteWithin he one_ne_zero]
  exact circleAverage_mono (CircleIntegrable.congr_codiscreteWithin he hf.1)
    hg.1 fun _ _ => min_le_right _ _
end Avg

open Avg
def shift (v u : ℂ) := v * (1-u) / (u+1)

lemma shift_real (u : ℂ) (y : ℝ) (hu : ‖u‖ = 1) (hu' : u ≠ -1) :
    ∃ t : ℝ, shift (y * Complex.I) u = t := by
  apply Complex.conj_eq_iff_real.mp
  have h₁ : u + 1 ≠ 0 := by exact mt add_eq_zero_iff_eq_neg.mp hu'
  have h₂ : conj u + 1 ≠ 0 := by
    simpa using (map_ne_zero_iff (starRingEnd ℂ) (by exact star_injective)).mpr h₁
  have hc : u * conj u = 1 := by
    rw [Complex.mul_conj',hu]
    simp
  unfold shift
  simp only [map_div₀,map_mul,map_sub,map_add,map_one,Complex.conj_ofReal,Complex.conj_I]
  rw [div_eq_div_iff h₂ h₁]
  linear_combination 2 * (y:ℂ) * Complex.I * hc

lemma mean_cayley (z v : ℂ) :
    Avg (cayleyLog z v) (circleAverage (cayleyLog z v) 0 1) := by
  refine ⟨?_, rfl⟩
  unfold cayleyLog
  exact (MeromorphicOn.circleIntegrable_log_norm
    (f := fun u => (z-v)*u+(z+v)) (fun _ _ => by fun_prop)).sub
    (MeromorphicOn.circleIntegrable_log_norm (f := fun u => u+1) (fun _ _ => by fun_prop))

lemma ae_cayley (z v : ℂ) (hv : v ≠ 0) :
    ∀ᶠ u in onCircle, z + shift v u ≠ 0 ∧ cayleyLog z v u = log ‖z + shift v u‖ := by
  filter_upwards [compl_singleton_mem_codiscreteWithin (-1:ℂ),
    compl_singleton_mem_codiscreteWithin (-(z+v)/(z-v))] with u hu h₂
  have h₁ : u+1 ≠ 0 := mt add_eq_zero_iff_eq_neg.mp (show u ≠ -1 from hu)
  have hn : (z-v)*u+(z+v) ≠ 0 := by
    intro h
    by_cases h' : z-v = 0
    · rw [h',zero_mul,zero_add] at h
      apply hv
      linear_combination (h - h') / 2
    · apply (show u ≠ -(z+v)/(z-v) from h₂)
      rw [eq_div_iff h', mul_comm, ← add_eq_zero_iff_eq_neg]
      exact h
  have hs : z + shift v u = ((z-v)*u+(z+v))/(u+1) := by
    unfold shift
    field_simp
    ring
  rw [hs]
  refine ⟨div_ne_zero hn h₁, ?_⟩
  rw [norm_div,log_div (norm_ne_zero_iff.mpr hn) (norm_ne_zero_iff.mpr h₁)]
  rfl


def shiftedFactor (p : P) (s v : ℂ) (r : ℂ → ℂ) (u : ℂ) :=
  logLead p + ∑ z ∈ rootsOf p,
    (cayleyLog (s-r z) v u + cayleyLog (s+r z) v u)

lemma mean_factor (p : P) (s v : ℂ) (r : ℂ → ℂ) :
    Avg (shiftedFactor p s v r) (mapped p s v r) := by
  unfold shiftedFactor mapped
  refine (Avg.const _).add ?_
  exact Avg.sum (F := fun z u => cayleyLog (s-r z) v u + cayleyLog (s+r z) v u)
    _ fun z _ => (mean_cayley _ _).add (mean_cayley _ _)

lemma ae_paired (s v r : ℂ) (hv : v ≠ 0) :
    ∀ᶠ u in onCircle, (s+shift v u)^2-r^2 ≠ 0 ∧
      cayleyLog (s-r) v u + cayleyLog (s+r) v u =
        log ‖(s+shift v u)^2-r^2‖ := by
  filter_upwards [ae_cayley (s-r) v hv,ae_cayley (s+r) v hv] with u h₁ h₂
  have he : (s+shift v u)^2-r^2 = (s-r+shift v u)*(s+r+shift v u) := by ring
  rw [he,h₁.2,h₂.2,norm_mul,log_mul (norm_ne_zero_iff.mpr h₁.1) (norm_ne_zero_iff.mpr h₂.1)]
  exact ⟨mul_ne_zero h₁.1 h₂.1,rfl⟩

lemma ae_factor (p : P) (hp : p ≠ 0) (hn : (p.aroots ℂ).Nodup)
    (s v : ℂ) (hv : v ≠ 0) (r : ℂ → ℂ) (hr : ∀ z, (r z)^2=z) :
    ∀ᶠ u in onCircle, Polynomial.aeval ((s+shift v u)^2) p ≠ 0 ∧
      shiftedFactor p s v r u = log ‖Polynomial.aeval ((s+shift v u)^2) p‖ := by
  have h : ∀ᶠ u in onCircle, ∀ z ∈ rootsOf p, (s+shift v u)^2-z ≠ 0 ∧
      cayleyLog (s-r z) v u + cayleyLog (s+r z) v u = log ‖(s+shift v u)^2-z‖ := by
    apply (eventually_all_finset _).mpr
    intro z _
    simpa only [hr z] using ae_paired s v (r z) hv
  filter_upwards [h] with u hu
  have hz : (s+shift v u)^2 ∉ rootsOf p := fun e => (hu _ e).1 (sub_self _)
  have he := TraceRoots.log_eval hp hn _ hz
  refine ⟨he.1, ?_⟩
  rw [he.2]
  exact congrArg (logLead p + ·) (Finset.sum_congr rfl fun z hmem => (hu z hmem).2)

def dual (A : Finset P) (a : P → ℝ) (b : ℝ) (z : ℂ) : ℝ :=
  b + ∑ p ∈ A, a p * log ‖Polynomial.aeval z p‖

def shiftedDual (A : Finset P) (a : P → ℝ) (b : ℝ) (s v : ℂ) (r : ℂ → ℂ) (u : ℂ) :=
  b + ∑ p ∈ A, a p * shiftedFactor p s v r u

lemma mean_dual (A : Finset P) (a : P → ℝ) (b : ℝ) (s v : ℂ) (r : ℂ → ℂ) :
    Avg (shiftedDual A a b s v r) (b + ∑ p ∈ A, a p * mapped p s v r) := by
  unfold shiftedDual
  exact (Avg.const _).add (Avg.sum (F:=fun p u => a p * shiftedFactor p s v r u)
    _ fun p _ => (mean_factor p s v r).scale (a p))

def regular (A : Finset P) (z : ℂ) : Prop := ∀ p ∈ A, Polynomial.aeval z p ≠ 0

lemma ae_dual (A : Finset P) (a : P → ℝ) (b : ℝ)
    (hp : ∀ p ∈ A, p ≠ 0) (hn : ∀ p ∈ A, (p.aroots ℂ).Nodup)
    (s v : ℂ) (hv : v ≠ 0) (r : ℂ → ℂ) (hr : ∀ z, (r z)^2=z) :
    ∀ᶠ u in onCircle, regular A ((s+shift v u)^2) ∧
      shiftedDual A a b s v r u = dual A a b ((s+shift v u)^2) := by
  have h : ∀ᶠ u in onCircle, ∀ p ∈ A, Polynomial.aeval ((s+shift v u)^2) p ≠ 0 ∧
      shiftedFactor p s v r u = log ‖Polynomial.aeval ((s+shift v u)^2) p‖ :=
    (eventually_all_finset _).mpr fun p hi => ae_factor p (hp p hi) (hn p hi) s v hv r hr
  filter_upwards [h] with u hu
  exact ⟨fun p hi => (hu p hi).1, congrArg (b + ·)
    (Finset.sum_congr rfl fun p hi => congrArg (a p * ·) (hu p hi).2)⟩

lemma mean_model (y : ℝ) (hy : 0 < y) :
    Avg (cayleyLog Complex.I (y*Complex.I)) (log (1+y)) := by
  have h : ‖Complex.I - y*Complex.I‖ ≤ 1+y := by
    simpa [abs_of_pos hy] using norm_sub_le Complex.I ((y:ℂ)*Complex.I)
  have h' : ‖Complex.I + y*Complex.I‖ = 1+y := by
    rw [show Complex.I + y*Complex.I = ((1+y : ℝ):ℂ)*Complex.I by push_cast; ring,
      norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs, abs_of_pos (by positivity)]
  exact ⟨(mean_cayley _ _).1, by rw [cayley_mean,h',max_eq_right h]⟩

lemma model_log (t : ℝ) : 2 * log ‖Complex.I + (t:ℂ)‖ = log (1 + t^2) := by
  have he : ‖Complex.I + (t:ℂ)‖^2 = 1+t^2 := by
    rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
    simp
    ring
  rw [← he,log_pow]
  norm_num


/-- Constant in the symmetrized growth estimate. -/
def symConst (M : ℝ) := 4 + 2*M + (2+2*M*log (2*M))/log 2

lemma symConst_nonneg {M : ℝ} (hM : 1 ≤ M) : 0 ≤ symConst M := by
  have h := log_nonneg (show 1 ≤ 2*M by linarith)
  have hm : 0 < M := by linarith
  unfold symConst
  positivity

lemma growth_aux {M s t : ℝ} (hM : 1 ≤ M) :
    M * (1+log (1+(s+t)^2)) ≤
      s^2+(1+M*log (2*M)) + M*log (1+t^2) := by
  have hm : 0 < M := by linarith
  have hb : 1+(s+t)^2 ≤ (2+2*s^2)*(1+t^2) := by
    nlinarith [sq_nonneg (s-t), mul_nonneg (sq_nonneg s) (sq_nonneg t)]
  have hl := log_le_log (by positivity) hb
  rw [log_mul (by positivity) (by positivity)] at hl
  have h₁ := log_le_sub_one_of_pos (show 0 < (2+2*s^2)/(2*M) by positivity)
  rw [log_div (by positivity) (by positivity), le_sub_iff_add_le,
    le_div_iff₀ (by positivity)] at h₁
  linarith [mul_le_mul_of_nonneg_left hl hm.le]

lemma sym_growth {M s t u v : ℝ} (hM : 1 ≤ M)
    (hu : u ≤ (s+t)^2) (hv : v ≤ (s-t)^2)
    (hu' : u ≤ M*(1+log (1+(s+t)^2))) (hv' : v ≤ M*(1+log (1+(s-t)^2))) :
    u+v ≤ 2*s^2 + symConst M * log (1+t^2) := by
  have hm : 0 < M := by linarith
  have h₁ := log_nonneg (show 1 ≤ 1+t^2 by linarith [sq_nonneg t])
  have h₂ := log_nonneg (show 1 ≤ 2*M by linarith)
  have h₃ : 0 < log 2 := log_pos (by norm_num)
  have hx : 0 ≤ (2+2*M*log (2*M))/log 2 := by positivity
  unfold symConst
  rcases le_total (t^2) 1 with ht|ht
  · have hlow := one_sub_inv_le_log_of_pos (show 0 < 1+t^2 by positivity)
    have ht' : t^2/2 ≤ 1-(1+t^2)⁻¹ := by
      rw [le_sub_comm,inv_eq_one_div,div_le_iff₀ (by positivity)]
      nlinarith [mul_le_of_le_one_right (sq_nonneg t) ht]
    linarith [mul_nonneg hm.le h₁, mul_nonneg hx h₁]
  · have hlog := log_le_log (show (0:ℝ)<2 by norm_num) (show 2 ≤ 1+t^2 by linarith)
    have hbig := mul_le_mul_of_nonneg_left hlog hx
    rw [div_mul_cancel₀ _ h₃.ne'] at hbig
    have hu'' := hu'.trans (growth_aux (s:=s) (t:=t) hM)
    have hv'' := growth_aux (s:=s) (t:=-t) hM
    rw [neg_sq,← sub_eq_add_neg] at hv''
    linarith

variable {A : Finset P} {a : P → ℝ} {b M : ℝ}

structure Major (A : Finset P) (a : P → ℝ) (b M : ℝ) : Prop where
  nonzero : ∀ p ∈ A, p ≠ 0
  simple : ∀ p ∈ A, (p.aroots ℂ).Nodup
  nonneg : ∀ p ∈ A, 0 ≤ a p
  one_le : 1 ≤ M
  linear : ∀ x : ℝ, 0 ≤ x → regular A x → dual A a b x ≤ x
  growth : ∀ x : ℝ, 0 ≤ x → regular A x → dual A a b x ≤ M*(1+log (1+x))

lemma model_major (h : Major A a b M) (s t : ℝ) (hpos : regular A (((s:ℂ)+t)^2))
    (hneg : regular A (((s:ℂ)-t)^2)) :
    dual A a b ((s+t:ℂ)^2) + dual A a b ((s-t:ℂ)^2) ≤
      2*s^2 + (2*symConst M) * log ‖Complex.I + (t:ℂ)‖ := by
  have h₁ : regular A (((s+t)^2:ℝ):ℂ) := by push_cast; exact hpos
  have h₂ : regular A (((s-t)^2:ℝ):ℂ) := by push_cast; exact hneg
  have hm := sym_growth h.one_le (h.linear _ (sq_nonneg (s+t)) h₁)
    (h.linear _ (sq_nonneg (s-t)) h₂) (h.growth _ (sq_nonneg (s+t)) h₁)
    (h.growth _ (sq_nonneg (s-t)) h₂)
  rw [← model_log t] at hm
  push_cast at hm
  linarith

/-- This is the upper estimate for the sum of the two reflected Poisson shifts. -/
lemma avg_le (h : Major A a b M) (s y : ℝ) (hy : 0 < y)
    (r : ℂ → ℂ) (hr : ∀ z, (r z)^2=z) :
    (b + ∑ p ∈ A, a p * mapped p s (y*Complex.I) r) +
    (b + ∑ p ∈ A, a p * mapped p s (-(y*Complex.I)) r) ≤
      2*s^2 + (2*symConst M)*log (1+y) := by
  let v := (y:ℂ)*Complex.I
  have hv : v ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hy.ne') Complex.I_ne_zero
  apply ((mean_dual A a b s v r).add (mean_dual A a b s (-v) r)).le
    ((Avg.const (2*s^2)).add ((mean_model y hy).scale (2*symConst M)))
  filter_upwards [ae_dual A a b h.nonzero h.simple s v hv r hr,
    ae_dual A a b h.nonzero h.simple s (-v) (neg_ne_zero.mpr hv) r hr,
    ae_cayley Complex.I v hv, self_mem_codiscreteWithin (sphere (0:ℂ) |(1:ℝ)|),
    compl_singleton_mem_codiscreteWithin (-1:ℂ)] with u hu hu' h₀ hm hn
  have hnorm : ‖u‖ = 1 := by simpa [mem_sphere_iff_norm] using hm
  obtain ⟨t,ht⟩ := shift_real u y hnorm hn
  have he : shift (-v) u = -shift v u := by simp [shift, neg_div]
  have ht' : shift v u = (t:ℂ) := ht
  rw [hu.2,hu'.2,h₀.2,he,ht',← sub_eq_add_neg]
  rw [ht'] at hu
  rw [he,ht',← sub_eq_add_neg] at hu'
  exact model_major h s t hu.1 hu'.1


/-- Uniform endpoint-inclusive truncation (6) from the ordinary minorant
and the growth envelope, including points that are roots. -/
theorem pointwise (h : Major A a b M) (x y : ℝ) (hx : 0 ≤ x) (hy : 0 < y) :
    b + (∑ p ∈ A, a p * truncated p x y) ≤ x + symConst M * y := by
  choose r hr using fun z : ℂ => IsAlgClosed.exists_pow_nat_eq z (show 0 < 2 by decide)
  let v := (y:ℂ)*Complex.I
  let s := Real.sqrt x
  have hs : s^2 = x := Real.sq_sqrt hx
  have hs' : (s:ℂ)^2 = (x:ℂ) := by rw [← Complex.ofReal_pow,hs]
  have hv : v ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hy.ne') Complex.I_ne_zero
  have hv' : ‖v‖ = y := by
    unfold v
    rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hy]
  have h₁ := finite_cayley A a b _ h.nonneg s v hv r hr le_rfl
  have h₂ := finite_cayley A a b _ h.nonneg s (-v) (neg_ne_zero.mpr hv) r hr le_rfl
  rw [hs',hv'] at h₁
  rw [hs',norm_neg,hv'] at h₂
  have he := avg_le h s y hy r hr
  rw [hs] at he
  have hlog : log (1+y) ≤ y := by linarith [log_le_sub_one_of_pos (show 0 < 1+y by positivity)]
  have hm := mul_le_mul_of_nonneg_left hlog (symConst_nonneg h.one_le)
  unfold v at h₁ h₂
  linarith

/-- Finite exceptional-polynomial bound. The two analytic inputs are the
unregularized linear inequality and the logarithmic growth bound in Major. -/
theorem exceptions (h : Major A a b M)
    (hsep : ∀ R : P, TraceExceptions.Target R → ∀ p ∈ A, R ≠ p → ¬ R ∣ p)
    (B : Finset P) (ht : ∀ R ∈ B, TraceExceptions.Target R) (δ y : P → ℝ)
    (hy : ∀ R ∈ B, 0 < y R ∧ y R < 1)
    (hgap : ∀ R ∈ B, δ R + symConst M*y R ≤ b - TraceExceptions.mean R) :
    ∑ R ∈ B, (R.natDegree : ℝ)*δ R/(2*Real.log (1/y R)) ≤
    ∑ p ∈ A, (p.natDegree : ℝ)*a p :=
  TraceExceptions.exceptional_sum
    (TraceExceptions.minorant_of_truncation h.nonneg h.nonzero h.simple hsep
      (fun x y hx hy _ => pointwise h x y hx hy)) B ht δ y hy hgap

#print axioms pointwise
#print axioms exceptions

#print axioms sym_growth
#print axioms avg_le

#print axioms ae_dual
#print axioms mean_model

#print axioms ae_cayley
#print axioms shift_real
end TraceMajorant
end
