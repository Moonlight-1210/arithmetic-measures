import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Integer Chebyshev lower bounds imply the simultaneous finite test
inequalities with arbitrary nonnegative real weights.

The integer case uses the exact degree of a product over a domain.
For real weights, round down a common dilation. Since each truncated
logarithm has a uniform lower bound, the rounding loss is bounded
independently of the dilation and the point of evaluation.
-/
noncomputable section
open Polynomial Real
open scoped Classical
namespace ChebProduct

def Lower (K : Set ℝ) (H : ℝ) : Prop :=
  ∀ p : Polynomial ℤ, p ≠ 0 →
    ∃ x ∈ K, exp (-H * p.natDegree) ≤ ‖aeval (x:ℂ) p‖

variable {K : Set ℝ} {H : ℝ} {ι : Type*}

lemma Lower.nonempty (h : Lower K H) : K.Nonempty := by
  obtain ⟨x,hx,_⟩ := h 1 one_ne_zero
  exact ⟨x,hx⟩

theorem Lower.integer (h : Lower K H) (s : Finset ι)
    (P : ι → Polynomial ℤ) (n : ι → ℕ) (c : ι → ℝ)
    (hp : ∀ i ∈ s, P i ≠ 0) (hc : ∀ i ∈ s, 0 < c i) :
    ∃ x ∈ K, 0 ≤ ∑ i ∈ s, (n i : ℝ) *
      (log (max (c i) ‖aeval (x:ℂ) (P i)‖) + H * (P i).natDegree) := by
  have hn : ∀ i ∈ s, P i ^ n i ≠ 0 := fun i hi => pow_ne_zero _ (hp i hi)
  obtain ⟨x,hx,he⟩ := h (∏ i ∈ s, P i ^ n i) (Finset.prod_ne_zero_iff.mpr hn)
  refine ⟨x,hx,?_⟩
  rw [natDegree_prod s _ hn, map_prod, norm_prod] at he
  simp only [natDegree_pow,map_pow,norm_pow,Nat.cast_sum,Nat.cast_mul] at he
  let t := fun i => max (c i) ‖aeval (x:ℂ) (P i)‖
  have ht (i : ι) (hi : i ∈ s) : 0 < t i := (hc i hi).trans_le (le_max_left _ _)
  have he' := he.trans (show (∏ i ∈ s, ‖aeval (x:ℂ) (P i)‖ ^ n i) ≤
      ∏ i ∈ s, t i ^ n i from
    Finset.prod_le_prod (fun i _ => by positivity)
      (fun i _ => pow_le_pow_left₀ (norm_nonneg _) (le_max_right _ _) _))
  have hl := log_le_log (exp_pos _) he'
  rw [log_exp,log_prod (fun i hi => pow_ne_zero (n i) (ht i hi).ne')] at hl
  simp only [log_pow] at hl
  have hs : (∑ i ∈ s, (n i : ℝ)*(log (t i) + H*(P i).natDegree)) =
      (∑ i ∈ s, (n i : ℝ)*log (t i)) +
      H * (∑ i ∈ s, (n i : ℝ)*(P i).natDegree) := by
    rw [Finset.mul_sum,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hs]
  linarith

lemma floor_error {r a b : ℝ} (hr : 0 ≤ r) (ha : a ≤ b) :
    (⌊r⌋₊:ℝ) * b ≤ r*b + |a| := by
  have h₀ : 0 ≤ r - (⌊r⌋₊:ℝ) := sub_nonneg.mpr (Nat.floor_le hr)
  have h₁ : r - (⌊r⌋₊:ℝ) ≤ 1 := by linarith [Nat.lt_floor_add_one r]
  have h₂ := mul_le_mul_of_nonneg_left ((neg_abs_le a).trans ha) h₀
  have h₃ := mul_le_mul_of_nonneg_right h₁ (abs_nonneg a)
  linarith

lemma continuous_test (p : Polynomial ℤ) (c H : ℝ) (hc : 0 < c) :
    Continuous (fun x : ℝ => log (max c ‖aeval (x:ℂ) p‖) + H*p.natDegree) := by
  have he : Continuous (fun x : ℝ => aeval (x:ℂ) p) :=
    p.continuous_aeval.comp Complex.continuous_ofReal
  exact ((continuous_const.max he.norm).log
    (fun _ => (hc.trans_le (le_max_left _ _)).ne')).add continuous_const

theorem Lower.weighted (h : Lower K H) (hk : IsCompact K) (s : Finset ι)
    (P : ι → Polynomial ℤ) (w c : ι → ℝ)
    (hp : ∀ i ∈ s, P i ≠ 0) (hw : ∀ i ∈ s, 0 ≤ w i) (hc : ∀ i ∈ s, 0 < c i) :
    ∃ x ∈ K, 0 ≤ ∑ i ∈ s, w i *
      (log (max (c i) ‖aeval (x:ℂ) (P i)‖) + H * (P i).natDegree) := by
  let f (i : ι) (x : ℝ) := log (max (c i) ‖aeval (x:ℂ) (P i)‖) + H*(P i).natDegree
  let a (i : ι) := log (c i) + H*(P i).natDegree
  let G (x : ℝ) := ∑ i ∈ s, w i * f i x
  have hG : Continuous G := continuous_finsetSum s fun i hi =>
    continuous_const.mul (continuous_test (P i) (c i) H (hc i hi))
  obtain ⟨y,hy,hy'⟩ := hk.exists_isMaxOn h.nonempty hG.continuousOn
  refine ⟨y,hy,show 0 ≤ G y from ?_⟩
  by_contra! ht
  let E := ∑ i ∈ s, |a i|
  obtain ⟨N,hN⟩ := exists_nat_gt (E/(-G y))
  have hbad := (div_lt_iff₀ (neg_pos.mpr ht)).mp hN
  let n (i : ι) := ⌊(N:ℝ)*w i⌋₊
  obtain ⟨x,hx,he⟩ := h.integer s P n c hp hc
  have hf (i : ι) (hi : i ∈ s) : a i ≤ f i x :=
    add_le_add_left (log_le_log (hc i hi) (le_max_left _ _)) _
  have hsum : (∑ i ∈ s, (n i:ℝ) * f i x) ≤ (N:ℝ) * G x + E := by
    unfold G E
    rw [Finset.mul_sum,← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i hi => ?_
    rw [← mul_assoc]
    exact floor_error (mul_nonneg (Nat.cast_nonneg _) (hw i hi)) (hf i hi)
  have htop := mul_le_mul_of_nonneg_left (show G x ≤ G y from hy' hx)
    (Nat.cast_nonneg (α:=ℝ) N)
  linarith [he.trans hsum]

#print axioms Lower.integer
#print axioms Lower.weighted
end ChebProduct
end
