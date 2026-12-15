import ChebProduct
import CompactLog

/-! Weighted integer Chebyshev duality, using actual degrees even in
the presence of constants. W is the trial level minus the external field. -/
noncomputable section
open Real MeasureTheory Filter Polynomial
open scoped Classical
namespace ChebWeighted
abbrev P := Polynomial ℤ
abbrev Index := {p : P // p ≠ 0} × ℕ

def normAt (p : P) (W : ℝ → ℝ) (x : ℝ) : ℝ :=
  exp (W x * p.natDegree) * ‖aeval (x:ℂ) p‖

def Lower (K : Set ℝ) (W : ℝ → ℝ) : Prop :=
  ∀ p : P, p ≠ 0 → ∃ x ∈ K, 1 ≤ normAt p W x

variable {K : Set ℝ} {W : ℝ → ℝ}

lemma cont (p : P) (hw : Continuous W) : Continuous (normAt p W) :=
  (Real.continuous_exp.comp (hw.mul continuous_const)).mul (p.continuous_aeval.comp Complex.continuous_ofReal).norm

lemma Lower.nonempty (h : Lower K W) : K.Nonempty := by
  obtain ⟨x,hx,_⟩ := h 1 one_ne_zero
  exact ⟨x,hx⟩

def test (W : ℝ → ℝ) (i : Index) (x : ℝ) :=
  log (max (exp (-(i.2:ℝ))) (normAt i.1.val W x))

lemma test_cont (hw : Continuous W) (i : Index) : Continuous (test W i) :=
  (continuous_const.max (cont _ hw)).log fun _ => (lt_max_of_lt_left (exp_pos _)).ne'

lemma test_lb (i : Index) (x : ℝ) : -(i.2:ℝ) ≤ test W i x := by
  simpa [test] using log_le_log (exp_pos (-(i.2:ℝ)))
    (le_max_left _ (normAt i.1.val W x))

lemma Lower.integer (h : Lower K W) {m : ℕ} (t : Fin m → Index) (n : Fin m → ℕ) :
    ∃ x ∈ K, 0 ≤ ∑ i, (n i:ℝ)*test W (t i) x := by
  let p := fun i => (t i).1.val
  have hn : ∀ i ∈ Finset.univ, p i ^ n i ≠ 0 :=
    fun i _ => pow_ne_zero _ (t i).1.property
  obtain ⟨x,hx,he⟩ := h (∏ i, p i ^ n i) (Finset.prod_ne_zero_iff.mpr hn)
  refine ⟨x,hx,?_⟩
  have hf : normAt (∏ i, p i ^ n i) W x = ∏ i, normAt (p i) W x ^ n i := by
    unfold normAt
    rw [natDegree_prod _ _ hn,map_prod,norm_prod]
    simp only [natDegree_pow,map_pow,norm_pow,Nat.cast_sum,Nat.cast_mul,mul_pow,
      Finset.prod_mul_distrib,Finset.mul_sum,Real.exp_sum]
    congr 1
    exact Finset.prod_congr rfl fun i _ => by rw [← Real.exp_nat_mul]; congr 1; ring
  rw [hf] at he
  let g := fun i => max (exp (-((t i).2:ℝ))) (normAt (p i) W x)
  have hp (i : Fin m) : 0 < g i := lt_max_of_lt_left (exp_pos _)
  have hh : 1 ≤ ∏ i, g i ^ n i :=
    he.trans (Finset.prod_le_prod (fun i _ => by unfold normAt; positivity)
      (fun i _ => pow_le_pow_left₀ (by unfold normAt; positivity) (le_max_right _ _) _))
  have hlog := log_nonneg hh
  rw [log_prod (fun i _ => pow_ne_zero (n i) (hp i).ne')] at hlog
  simp only [log_pow] at hlog
  exact hlog

lemma Lower.weighted (h : Lower K W) (hk : IsCompact K) (hw : Continuous W)
    (m : ℕ) (t : Fin m → Index) (w : Fin m → ℝ) (hn : ∀ i, 0 ≤ w i) :
    ∃ x ∈ K, 0 ≤ ∑ i, w i * test W (t i) x := by
  let G := fun x => ∑ i, w i * test W (t i) x
  have hc : Continuous G :=
    continuous_finsetSum _ fun i _ => continuous_const.mul (test_cont hw (t i))
  obtain ⟨y,hy,hy'⟩ := hk.exists_isMaxOn h.nonempty hc.continuousOn
  refine ⟨y,hy,show 0 ≤ G y from ?_⟩
  by_contra! ht
  let E := ∑ i, |-((t i).2:ℝ)|
  obtain ⟨N,hN⟩ := exists_nat_gt (E/(-G y))
  have hbad := (div_lt_iff₀ (neg_pos.mpr ht)).mp hN
  let n := fun i => ⌊(N:ℝ)*w i⌋₊
  obtain ⟨x,hx,he⟩ := h.integer t n
  have hsum : (∑ i, (n i:ℝ)*test W (t i) x) ≤ (N:ℝ)*G x + E := by
    unfold G E
    rw [Finset.mul_sum,← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← mul_assoc]
    exact ChebProduct.floor_error (mul_nonneg (Nat.cast_nonneg _) (hn i)) (test_lb _ _)
  have htop := mul_le_mul_of_nonneg_left (show G x ≤ G y from hy' hx)
    (Nat.cast_nonneg (α:=ℝ) N)
  linarith [he.trans hsum]

#print axioms Lower.integer
#print axioms Lower.weighted
end ChebWeighted
