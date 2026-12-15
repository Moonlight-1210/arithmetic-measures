import DigitBlocks
import CubicKernel
import CubicDisk
import CubicSplit
import SweepBase
import SweepHeight
import Mathlib.NumberTheory.Real.Irrational

/-!
Unimodular orbit action on polynomials with one real root and `m ≥ 1` conjugate pairs
(degree `d = 2m + 1 ≥ 3`), exact disk product formulas (5)-(6), height bounds (7),
and the explicit lower bound (8) `E ≥ c_f * √(A * B)` via `DigitBlocks`, linked
directly to `SweepHeight.H` and `CubicKernel.self`.
-/

noncomputable section
open Real Polynomial TraceRoots TraceNormalize ChebBernstein SweepBase SweepHeight CubicKernel
open scoped Classical ComplexConjugate

namespace NeonDigitLower

/-- An element `T = [[a, b], [c, h]] ∈ GL_2(ℤ)`. -/
structure Unimodular where
  a : ℤ
  b : ℤ
  c : ℤ
  h : ℤ
  det_abs : |a * h - b * c| = 1

namespace Unimodular

def det (T : Unimodular) : ℤ := T.a * T.h - T.b * T.c

lemma det_sq (T : Unimodular) : T.det ^ 2 = 1 := by
  have h : |T.det| = 1 := T.det_abs
  rcases abs_eq (show (0 : ℤ) ≤ 1 by decide) |>.mp h with h1 | h1
  · rw [h1]; decide
  · rw [h1]; decide

lemma det_ne_zero (T : Unimodular) : T.det ≠ 0 := by
  intro h0
  have := T.det_sq
  rw [h0] at this
  norm_num at this

lemma abs_det_real (T : Unimodular) : |(T.det : ℝ)| = 1 := by
  exact_mod_cast T.det_abs

lemma norm_det_complex (T : Unimodular) : ‖(T.det : ℂ)‖ = 1 := by
  rw [Complex.norm_intCast, T.abs_det_real]

/-- Projective inverse `[[h, -b], [-c, a]]` (same determinant as `T`). -/
def inv (T : Unimodular) : Unimodular where
  a := T.h
  b := -T.b
  c := -T.c
  h := T.a
  det_abs := by
    have : T.h * T.a - (-T.b) * (-T.c) = T.a * T.h - T.b * T.c := by ring
    rw [this]
    exact T.det_abs

lemma inv_det (T : Unimodular) : T.inv.det = T.det := by
  unfold inv det; ring

lemma inv_inv (T : Unimodular) : T.inv.inv = T := by
  cases T
  simp [inv]

/-- Complex Möbius action `T ξ = (a ξ + b) / (c ξ + h)`. -/
def act (T : Unimodular) (z : ℂ) : ℂ :=
  ((T.a : ℂ) * z + (T.b : ℂ)) / ((T.c : ℂ) * z + (T.h : ℂ))

/-- Real Möbius action `T x = (a x + b) / (c x + h)`. -/
def actR (T : Unimodular) (x : ℝ) : ℝ :=
  ((T.a : ℝ) * x + (T.b : ℝ)) / ((T.c : ℝ) * x + (T.h : ℝ))

lemma act_ofReal (T : Unimodular) (x : ℝ) : T.act (x : ℂ) = (T.actR x : ℂ) := by
  unfold act actR
  push_cast
  rfl

lemma act_conj (T : Unimodular) (z : ℂ) : T.act (conj z) = conj (T.act z) := by
  unfold act
  simp only [map_div₀, map_add, map_mul, map_intCast]

lemma denom_conj_norm (T : Unimodular) (z : ℂ) :
    ‖(T.c : ℂ) * conj z + (T.h : ℂ)‖ = ‖(T.c : ℂ) * z + (T.h : ℂ)‖ := by
  have he : (T.c : ℂ) * conj z + (T.h : ℂ) = conj ((T.c : ℂ) * z + (T.h : ℂ)) := by
    simp only [map_add, map_mul, map_intCast]
  rw [he, Complex.norm_conj]

/-- Signed difference identity (1). -/
lemma act_sub (T : Unimodular) {z w : ℂ}
    (hz : (T.c : ℂ) * z + (T.h : ℂ) ≠ 0) (hw : (T.c : ℂ) * w + (T.h : ℂ) ≠ 0) :
    T.act z - T.act w =
      (T.det : ℂ) * (z - w) / (((T.c : ℂ) * z + (T.h : ℂ)) * ((T.c : ℂ) * w + (T.h : ℂ))) := by
  unfold act det
  rw [div_sub_div _ _ hz hw]
  congr 1
  push_cast
  ring

/-- Modulus difference identity (1). -/
lemma norm_act_sub (T : Unimodular) {z w : ℂ}
    (hz : (T.c : ℂ) * z + (T.h : ℂ) ≠ 0) (hw : (T.c : ℂ) * w + (T.h : ℂ) ≠ 0) :
    ‖T.act z - T.act w‖ =
      ‖z - w‖ / (‖(T.c : ℂ) * z + (T.h : ℂ)‖ * ‖(T.c : ℂ) * w + (T.h : ℂ)‖) := by
  rw [act_sub T hz hw, norm_div, norm_mul, norm_mul, T.norm_det_complex, one_mul]

/-- Imaginary part of `T z`. -/
lemma act_im (T : Unimodular) (z : ℂ) :
    (T.act z).im = (T.det : ℝ) * z.im / ‖(T.c : ℂ) * z + (T.h : ℂ)‖ ^ 2 := by
  unfold act
  rw [Complex.div_im]
  have hns : Complex.normSq ((T.c : ℂ) * z + (T.h : ℂ)) = ‖(T.c : ℂ) * z + (T.h : ℂ)‖ ^ 2 :=
    Complex.normSq_eq_norm_sq _
  rw [hns]
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.intCast_re, Complex.intCast_im, zero_mul, add_zero, sub_zero, det, Int.cast_sub,
    Int.cast_mul]
  ring

lemma act_im_ne_zero (T : Unimodular) {z : ℂ} (hz : (T.c : ℂ) * z + (T.h : ℂ) ≠ 0)
    (him : z.im ≠ 0) : (T.act z).im ≠ 0 := by
  rw [T.act_im z]
  have h1 : (T.det : ℝ) ≠ 0 := Int.cast_ne_zero.mpr T.det_ne_zero
  have h2 : ‖(T.c : ℂ) * z + (T.h : ℂ)‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hz)
  exact div_ne_zero (mul_ne_zero h1 him) h2

/-- Endpoint cutoff `Q(T) = max(|a|, |a - c|)`. -/
def Q (T : Unimodular) : ℝ := max |(T.a : ℝ)| |((T.a - T.c : ℤ) : ℝ)|

/-- Matrix sup norm `N(T) = max(|a|, |b|, |c|, |h|)`. -/
def N (T : Unimodular) : ℝ :=
  max (max |(T.a : ℝ)| |(T.b : ℝ)|) (max |(T.c : ℝ)| |(T.h : ℝ)|)

lemma one_le_Q (T : Unimodular) : 1 ≤ T.Q := by
  by_cases ha : T.a = 0
  · have hc : T.c ≠ 0 := by
      intro hc0
      have := T.det_ne_zero
      unfold det at this
      rw [ha, hc0] at this
      simp at this
    have h1 : (1 : ℝ) ≤ |((T.a - T.c : ℤ) : ℝ)| := by
      rw [ha, zero_sub, Int.cast_neg, abs_neg]
      exact_mod_cast Int.one_le_abs hc
    exact h1.trans (le_max_right _ _)
  · have h1 : (1 : ℝ) ≤ |(T.a : ℝ)| := by exact_mod_cast Int.one_le_abs ha
    exact h1.trans (le_max_left _ _)

lemma Q_pos (T : Unimodular) : 0 < T.Q := zero_lt_one.trans_le T.one_le_Q

lemma Q_le_two_N (T : Unimodular) : T.Q ≤ 2 * T.N := by
  unfold Q N
  have ha : |(T.a : ℝ)| ≤ max (max |(T.a : ℝ)| |(T.b : ℝ)|) (max |(T.c : ℝ)| |(T.h : ℝ)|) :=
    (le_max_left _ _).trans (le_max_left _ _)
  have hc : |(T.c : ℝ)| ≤ max (max |(T.a : ℝ)| |(T.b : ℝ)|) (max |(T.c : ℝ)| |(T.h : ℝ)|) :=
    (le_max_left _ _).trans (le_max_right _ _)
  have hac : |((T.a - T.c : ℤ) : ℝ)| ≤ |(T.a : ℝ)| + |(T.c : ℝ)| := by
    rw [Int.cast_sub]
    exact abs_sub _ _
  exact max_le (by linarith [abs_nonneg (T.a : ℝ)]) (by linarith)

lemma N_pos (T : Unimodular) : 0 < T.N := by
  linarith [T.one_le_Q, T.Q_le_two_N]

lemma half_le_N (T : Unimodular) : (1 / 2 : ℝ) ≤ T.N := by
  linarith [T.one_le_Q, T.Q_le_two_N]

end Unimodular

/-! ### Disk preimage helpers for arbitrary nonreal points and real points outside `[0, 1]` -/

lemma norm_u_lt_one_of_im_ne_zero {z : ℂ} (hz : z.im ≠ 0) : ‖u z‖ < 1 := by
  refine (u_le z).lt_of_ne ?_
  intro he
  obtain ⟨x, _, hx⟩ := boundary he
  rw [J_u] at hx
  rw [hx, Complex.ofReal_im] at hz
  exact hz rfl

lemma u_conj_of_im_ne_zero {z : ℂ} (hz : z.im ≠ 0) : u (conj z) = conj (u z) := by
  rcases lt_or_gt_of_ne hz with hneg | hpos
  · have hc : 0 < (conj z).im := by rw [Complex.conj_im]; linarith
    have h := CubicDisk.conjugate hc
    rw [starRingEnd_self_apply] at h
    calc u (conj z) = conj (conj (u (conj z))) := (starRingEnd_self_apply _).symm
      _ = conj (u z) := by rw [← h]
  · exact CubicDisk.conjugate hpos

lemma norm_u_lt_one_of_real_not_mem_I {s : ℝ} (hs : s ∉ ChebUnit.I) : ‖u (s : ℂ)‖ < 1 := by
  refine (u_le (s : ℂ)).lt_of_ne ?_
  intro he
  obtain ⟨x, hx, h⟩ := boundary he
  rw [J_u] at h
  have : s = x := Complex.ofReal_injective h
  exact hs (this ▸ hx)

lemma u_real_im_zero {s : ℝ} (hs : s ∉ ChebUnit.I) : (u (s : ℂ)).im = 0 := by
  have hlt := norm_u_lt_one_of_real_not_mem_I hs
  have hne : conj (u (s : ℂ)) ≠ 0 := by
    rw [← norm_ne_zero_iff, Complex.norm_conj]
    exact norm_ne_zero_iff.mpr (u_ne (s : ℂ))
  have hconj : u (s : ℂ) = conj (u (s : ℂ)) := by
    apply CubicDisk.unique hne (by rwa [Complex.norm_conj])
    have h := congrArg (conj : ℂ → ℂ) (J_u (s : ℂ))
    simpa [J, map_ofNat] using h
  have hi := congrArg Complex.im hconj
  rw [Complex.conj_im] at hi
  linarith

lemma u_real_eq_re {s : ℝ} (hs : s ∉ ChebUnit.I) : u (s : ℂ) = ((u (s : ℂ)).re : ℂ) :=
  Complex.ext rfl (by rw [Complex.ofReal_im, u_real_im_zero hs])

lemma u_real_re_neg_of_neg {s : ℝ} (hs : s < 0) : (u (s : ℂ)).re < 0 := by
  have hni : s ∉ ChebUnit.I := fun h => not_lt_of_ge h.1 hs
  set t : ℝ := (u (s : ℂ)).re
  have hu : u (s : ℂ) = (t : ℂ) := u_real_eq_re hni
  have hne : t ≠ 0 := by
    intro h0
    apply u_ne (s : ℂ)
    rw [hu, h0, Complex.ofReal_zero]
  have hj := J_u (s : ℂ)
  rw [hu, J] at hj
  have hreal : ((t + 1) ^ 2 / 4) / t = s := by
    apply Complex.ofReal_injective
    simpa [Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_add] using hj
  have hlt : |t| < 1 := by
    have h1 := norm_u_lt_one_of_real_not_mem_I hni
    rwa [hu, Complex.norm_real, Real.norm_eq_abs] at h1
  have ht1 : 0 < t + 1 := by linarith [(abs_lt.mp hlt).1]
  have hsq : 0 < (t + 1) ^ 2 / 4 := by positivity
  by_contra hge
  push Not at hge
  have htpos : 0 < t := lt_of_le_of_ne hge hne.symm
  have hspos : 0 < s := hreal ▸ div_pos hsq htpos
  linarith

/-! ### Homogeneous polynomial action `P_T` and its arithmetic/root properties -/

/-- Degree-`n` homogeneous substitution `(a - c X)^n p((h X - b)/(a - c X))`. -/
def homTransform (n : ℕ) (p : P) (T : Unimodular) : P :=
  ∑ i ∈ Finset.range (n + 1),
    C (p.coeff i) * (C T.h * X - C T.b) ^ i * (C T.a - C T.c * X) ^ (n - i)

/-- Raw unimodular transform of `p`. -/
def rawTransform (p : P) (T : Unimodular) : P :=
  homTransform p.natDegree p T

/-- Leading-coefficient-positive unimodular transform `P_T`. -/
def polyTransform (p : P) (T : Unimodular) : P :=
  if 0 < (rawTransform p T).leadingCoeff then rawTransform p T else -rawTransform p T

lemma aeval_homTransform (n : ℕ) (p : P) (hn : p.natDegree ≤ n) (T : Unimodular)
    {x : ℂ} (hx : (T.a : ℂ) - (T.c : ℂ) * x ≠ 0) :
    aeval x (homTransform n p T) =
      ((T.a : ℂ) - (T.c : ℂ) * x) ^ n *
        aeval (((T.h : ℂ) * x - (T.b : ℂ)) / ((T.a : ℂ) - (T.c : ℂ) * x)) p := by
  unfold homTransform
  rw [map_sum, aeval_eq_sum_range' (Nat.lt_succ_of_le hn), Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hle : i ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  have hpow : ((T.a : ℂ) - (T.c : ℂ) * x) ^ n =
      ((T.a : ℂ) - (T.c : ℂ) * x) ^ (n - i) * ((T.a : ℂ) - (T.c : ℂ) * x) ^ i := by
    rw [← pow_add, Nat.sub_add_cancel hle]
  simp only [map_mul, map_pow, map_sub, aeval_C, aeval_X, algebraMap_int_eq,
    Int.coe_castRingHom, zsmul_eq_mul, div_pow]
  rw [hpow]
  have hpi : ((T.a : ℂ) - (T.c : ℂ) * x) ^ i ≠ 0 := pow_ne_zero i hx
  calc
    (p.coeff i : ℂ) * ((T.h : ℂ) * x - (T.b : ℂ)) ^ i * ((T.a : ℂ) - (T.c : ℂ) * x) ^ (n - i)
      = ((p.coeff i : ℂ) * ((T.h : ℂ) * x - (T.b : ℂ)) ^ i * ((T.a : ℂ) - (T.c : ℂ) * x) ^ (n - i)) *
          (((T.a : ℂ) - (T.c : ℂ) * x) ^ i / ((T.a : ℂ) - (T.c : ℂ) * x) ^ i) := by
        rw [div_self hpi, mul_one]
    _ = ((T.a : ℂ) - (T.c : ℂ) * x) ^ (n - i) * ((T.a : ℂ) - (T.c : ℂ) * x) ^ i *
          ((p.coeff i : ℂ) * (((T.h : ℂ) * x - (T.b : ℂ)) ^ i / ((T.a : ℂ) - (T.c : ℂ) * x) ^ i)) := by
        ring

lemma homTransform_natDegree_le (n : ℕ) (p : P) (T : Unimodular) :
    (homTransform n p T).natDegree ≤ n := by
  unfold homTransform
  refine (natDegree_sum_le _ _).trans (Finset.fold_max_le n |>.mpr ⟨Nat.zero_le n, ?_⟩)
  intro i hi
  have hle : i ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  have h1 : (C T.h * X - C T.b : P).natDegree ≤ 1 := by
    refine (natDegree_sub_le _ _).trans (max_le ?_ (by simp))
    exact (natDegree_C_mul_le _ _).trans (by simp)
  have h2 : (C T.a - C T.c * X : P).natDegree ≤ 1 := by
    refine (natDegree_sub_le _ _).trans (max_le (by simp) ?_)
    exact (natDegree_C_mul_le _ _).trans (by simp)
  calc
    (C (p.coeff i) * (C T.h * X - C T.b) ^ i * (C T.a - C T.c * X) ^ (n - i)).natDegree
      ≤ (C (p.coeff i) * (C T.h * X - C T.b) ^ i).natDegree +
        ((C T.a - C T.c * X) ^ (n - i)).natDegree := natDegree_mul_le
    _ ≤ ((C (p.coeff i)).natDegree + ((C T.h * X - C T.b) ^ i).natDegree) +
        ((C T.a - C T.c * X) ^ (n - i)).natDegree :=
      Nat.add_le_add_right natDegree_mul_le _
    _ ≤ (0 + i * (C T.h * X - C T.b).natDegree) +
        (n - i) * (C T.a - C T.c * X).natDegree := by
      rw [natDegree_C]
      exact Nat.add_le_add (Nat.add_le_add_left (natDegree_pow_le) _) natDegree_pow_le
    _ ≤ (0 + i * 1) + (n - i) * 1 := by
      gcongr
    _ = n := by omega

private lemma poly_eq_of_aeval_cofinite {p q : P} {S : Set ℂ} (hS : S.Finite)
    (heq : ∀ x : ℂ, x ∉ S → aeval x p = aeval x q) : p = q := by
  have hmap : p.map (algebraMap ℤ ℂ) = q.map (algebraMap ℤ ℂ) := by
    apply Polynomial.eq_of_infinite_eval_eq
    have hinf : (Sᶜ : Set ℂ).Infinite := Set.Infinite.sdiff Set.infinite_univ hS |>.mono (by simp)
    refine hinf.mono ?_
    intro x hx
    simpa only [Set.mem_ofPred_eq, eval_map_algebraMap] using heq x hx
  exact Polynomial.map_injective _ (FaithfulSMul.algebraMap_injective ℤ ℂ) hmap

lemma homTransform_mul {m n : ℕ} {p q : P} (hm : p.natDegree ≤ m) (hn : q.natDegree ≤ n)
    (T : Unimodular) :
    homTransform (m + n) (p * q) T = homTransform m p T * homTransform n q T := by
  have hdeg : (p * q).natDegree ≤ m + n := natDegree_mul_le.trans (Nat.add_le_add hm hn)
  let bad : Set ℂ := {x : ℂ | (T.a : ℂ) - (T.c : ℂ) * x = 0}
  have hbad : bad.Finite := by
    by_cases hc : T.c = 0
    · by_cases ha : T.a = 0
      · exfalso; have := T.det_ne_zero; unfold Unimodular.det at this; rw [ha, hc] at this; simp at this
      · have : bad = ∅ := by
          ext x; simp [bad, hc, ha]
        rw [this]; exact Set.finite_empty
    · have : bad = {((T.a : ℂ) / (T.c : ℂ))} := by
        ext x
        simp only [bad, Set.mem_ofPred_eq, Set.mem_singleton_iff]
        have hc' : (T.c : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hc
        constructor
        · intro h; field_simp; linear_combination -h
        · intro h; rw [h]; field_simp; ring
      rw [this]; exact Set.finite_singleton _
  refine poly_eq_of_aeval_cofinite hbad fun x hx => ?_
  have hx' : (T.a : ℂ) - (T.c : ℂ) * x ≠ 0 := hx
  rw [map_mul, aeval_homTransform (m + n) (p * q) hdeg T hx',
    aeval_homTransform m p hm T hx', aeval_homTransform n q hn T hx', map_mul, pow_add]
  ring

lemma homTransform_inv {n : ℕ} {p : P} (hn : p.natDegree ≤ n) (T : Unimodular) :
    homTransform n (homTransform n p T) T.inv = C (T.det ^ n) * p := by
  have hdeg := homTransform_natDegree_le n p T
  let bad : Set ℂ := {x : ℂ | (T.h : ℂ) + (T.c : ℂ) * x = 0}
  have hbad : bad.Finite := by
    by_cases hc : T.c = 0
    · by_cases hh : T.h = 0
      · exfalso; have := T.det_ne_zero; unfold Unimodular.det at this; rw [hh, hc] at this; simp at this
      · have : bad = ∅ := by
          ext x; simp [bad, hc, hh]
        rw [this]; exact Set.finite_empty
    · have : bad = {-((T.h : ℂ) / (T.c : ℂ))} := by
        ext x
        simp only [bad, Set.mem_ofPred_eq, Set.mem_singleton_iff]
        have hc' : (T.c : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hc
        constructor
        · intro h; field_simp; linear_combination h
        · intro h; rw [h]; field_simp; ring
      rw [this]; exact Set.finite_singleton _
  refine poly_eq_of_aeval_cofinite hbad fun x hx => ?_
  have hinv_den : (T.inv.a : ℂ) - (T.inv.c : ℂ) * x ≠ 0 := by
    have : (T.inv.a : ℂ) - (T.inv.c : ℂ) * x = (T.h : ℂ) + (T.c : ℂ) * x := by
      simp [Unimodular.inv, sub_eq_add_neg]
    rw [this]; exact hx
  have hden1 : (T.h : ℂ) + (T.c : ℂ) * x ≠ 0 := hx
  let y : ℂ := ((T.a : ℂ) * x + (T.b : ℂ)) / ((T.h : ℂ) + (T.c : ℂ) * x)
  have hy_eq : ((T.inv.h : ℂ) * x - (T.inv.b : ℂ)) / ((T.inv.a : ℂ) - (T.inv.c : ℂ) * x) = y := by
    simp only [Unimodular.inv, Int.cast_neg, sub_neg_eq_add, neg_mul, y]
  have hdet_ne : (T.det : ℂ) ≠ 0 := Int.cast_ne_zero.mpr T.det_ne_zero
  have hy_den_eq : (T.a : ℂ) - (T.c : ℂ) * y = (T.det : ℂ) / ((T.h : ℂ) + (T.c : ℂ) * x) := by
    apply mul_right_cancel₀ hden1
    dsimp [y, Unimodular.det]
    rw [sub_mul, mul_assoc, div_mul_cancel₀ _ hden1, div_mul_cancel₀ _ hden1]
    push_cast
    ring
  have hy_den_ne : (T.a : ℂ) - (T.c : ℂ) * y ≠ 0 := by
    rw [hy_den_eq]; exact div_ne_zero hdet_ne hden1
  have hy_num_eq : (T.h : ℂ) * y - (T.b : ℂ) =
      ((T.det : ℂ) * x) / ((T.h : ℂ) + (T.c : ℂ) * x) := by
    apply mul_right_cancel₀ hden1
    dsimp [y, Unimodular.det]
    rw [sub_mul, mul_assoc, div_mul_cancel₀ _ hden1, div_mul_cancel₀ _ hden1]
    push_cast
    ring
  have hy_back : ((T.h : ℂ) * y - (T.b : ℂ)) / ((T.a : ℂ) - (T.c : ℂ) * y) = x := by
    rw [hy_num_eq, hy_den_eq, div_div_div_cancel_right₀ hden1, mul_div_cancel_left₀ _ hdet_ne]
  rw [aeval_homTransform n (homTransform n p T) hdeg T.inv hinv_den, hy_eq,
    aeval_homTransform n p hn T hy_den_ne, hy_back, hy_den_eq]
  have h_inv_a : (T.inv.a : ℂ) - (T.inv.c : ℂ) * x = (T.h : ℂ) + (T.c : ℂ) * x := by
    simp [Unimodular.inv]
  rw [h_inv_a, map_mul, aeval_C, algebraMap_int_eq, Int.coe_castRingHom]
  dsimp only
  rw [Int.cast_pow, div_pow, ← mul_assoc, mul_div_assoc',
    mul_div_cancel_left₀ _ (pow_ne_zero n hden1)]

lemma homTransform_C (n : ℕ) (s : ℤ) (T : Unimodular) :
    homTransform n (C s) T = C s * (C T.a - C T.c * X) ^ n := by
  unfold homTransform
  rw [Finset.sum_eq_single 0]
  · simp
  · intro i _ hi
    rw [coeff_C, if_neg hi, map_zero, zero_mul, zero_mul]
  · intro h0
    exact False.elim (h0 (Finset.mem_range.mpr (Nat.succ_pos n)))

/-- No root of an irreducible integer polynomial of degree `≥ 2` satisfies a nontrivial
integer linear relation `u * ξ + v = 0`. -/
lemma root_linear_ne_zero {f : P} (hf : Factor f) (hd : 2 ≤ f.natDegree)
    {ξ : ℂ} (hξ : ξ ∈ rootsOf f) {u v : ℤ} (huv : u ≠ 0 ∨ v ≠ 0) :
    (u : ℂ) * ξ + (v : ℂ) ≠ 0 := by
  intro heq
  rcases eq_or_ne u 0 with rfl | hu
  · simp only [Int.cast_zero, zero_mul, zero_add] at heq
    have hv : v = 0 := Int.cast_eq_zero.mp heq
    exact huv.elim (fun h => h rfl) (fun h => h hv)
  · have hξ_eq : ξ = ((-v : ℚ) / (u : ℚ) : ℚ) := by
      push_cast
      have hu' : (u : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hu
      field_simp
      linear_combination heq
    let r : ℚ := (-v : ℚ) / (u : ℚ)
    have hr : aeval (r : ℂ) f = 0 := by
      have hroot := (mem_aroots.mp (Multiset.mem_toFinset.mp hξ)).2
      rwa [hξ_eq] at hroot
    have hrQ : (f.map (algebraMap ℤ ℚ)).eval r = 0 := by
      have h1 : aeval (r : ℂ) (f.map (algebraMap ℤ ℚ)) = 0 := by
        rwa [aeval_map_algebraMap]
      have h2 : aeval (algebraMap ℚ ℂ r) (f.map (algebraMap ℤ ℚ)) =
          algebraMap ℚ ℂ ((f.map (algebraMap ℤ ℚ)).eval r) :=
        aeval_algebraMap_apply_eq_algebraMap_eval r (f.map (algebraMap ℤ ℚ))
      exact (FaithfulSMul.algebraMap_injective ℚ ℂ) (by rw [map_zero, ← h2]; exact h1)
    have hdvd : (X - C r : ℚ[X]) ∣ f.map (algebraMap ℤ ℚ) := dvd_iff_isRoot.mpr hrQ
    have hirr : Irreducible (f.map (algebraMap ℤ ℚ)) := hf.rational
    have hnotu : ¬ IsUnit (X - C r : ℚ[X]) := by
      intro hu'
      have h0 := natDegree_eq_zero_of_isUnit hu'
      rw [natDegree_X_sub_C] at h0
      omega
    obtain ⟨q, hq⟩ := hdvd
    have hqu : IsUnit q := (hirr.isUnit_or_isUnit hq).resolve_left hnotu
    have hdegf : (f.map (algebraMap ℤ ℚ)).natDegree = f.natDegree :=
      natDegree_map_eq_of_injective (FaithfulSMul.algebraMap_injective ℤ ℚ) f
    have hdeg1 : (f.map (algebraMap ℤ ℚ)).natDegree = 1 := by
      rw [hq, natDegree_mul (X_sub_C_ne_zero r) hqu.ne_zero, natDegree_X_sub_C,
        natDegree_eq_zero_of_isUnit hqu]
    omega

lemma root_denom_ne_zero {f : P} (hf : Factor f) (hd : 2 ≤ f.natDegree)
    {ξ : ℂ} (hξ : ξ ∈ rootsOf f) (T : Unimodular) :
    (T.c : ℂ) * ξ + (T.h : ℂ) ≠ 0 := by
  refine root_linear_ne_zero hf hd hξ ?_
  by_contra h
  push Not at h
  have := T.det_ne_zero
  unfold Unimodular.det at this
  rw [h.1, h.2] at this
  simp at this

lemma irrational_of_real_root {f : P} (hf : Factor f) (hd : 2 ≤ f.natDegree)
    {β : ℝ} (hβ : (β : ℂ) ∈ rootsOf f) : Irrational β := by
  rintro ⟨r, hr⟩
  have heq : ((r.den : ℤ) : ℂ) * (β : ℂ) + (-r.num : ℤ) = 0 := by
    rw [← hr]
    have hden : (r.den : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr r.den_nz
    have hrR : (r : ℝ) = (r.num : ℝ) / (r.den : ℝ) := Rat.cast_def r
    rw [hrR]
    push_cast
    field_simp [hden]
    ring
  exact root_linear_ne_zero hf hd hβ (Or.inl (Int.natCast_ne_zero.mpr r.den_nz)) heq

/-- Explicit complex factorization of `rawTransform f T`. -/
theorem rawTransform_map_eq {f : P} (hf : Factor f) (hd : 2 ≤ f.natDegree) (T : Unimodular) :
    (rawTransform f T).map (algebraMap ℤ ℂ) =
      C ((f.leadingCoeff : ℂ) * ∏ ξ ∈ rootsOf f, ((T.c : ℂ) * ξ + (T.h : ℂ))) *
        ∏ ξ ∈ rootsOf f, (X - C (T.act ξ)) := by
  let d := f.natDegree
  let rhs : ℂ[X] :=
    C ((f.leadingCoeff : ℂ) * ∏ ξ ∈ rootsOf f, ((T.c : ℂ) * ξ + (T.h : ℂ))) *
      ∏ ξ ∈ rootsOf f, (X - C (T.act ξ))
  let bad : Set ℂ := {x : ℂ | (T.a : ℂ) - (T.c : ℂ) * x = 0}
  have hbad : bad.Finite := by
    by_cases hc : T.c = 0
    · by_cases ha : T.a = 0
      · exfalso; have := T.det_ne_zero; unfold Unimodular.det at this; rw [ha, hc] at this; simp at this
      · have : bad = ∅ := by ext x; simp [bad, hc, ha]
        rw [this]; exact Set.finite_empty
    · have : bad = {((T.a : ℂ) / (T.c : ℂ))} := by
        ext x; simp only [bad, Set.mem_ofPred_eq, Set.mem_singleton_iff]
        have hc' : (T.c : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hc
        constructor
        · intro h; field_simp; linear_combination -h
        · intro h; rw [h]; field_simp; ring
      rw [this]; exact Set.finite_singleton _
  apply Polynomial.eq_of_infinite_eval_eq
  have hinf : (badᶜ : Set ℂ).Infinite := Set.Infinite.sdiff Set.infinite_univ hbad |>.mono (by simp)
  refine hinf.mono ?_
  intro x hx
  have hx' : (T.a : ℂ) - (T.c : ℂ) * x ≠ 0 := hx
  change eval x ((rawTransform f T).map (algebraMap ℤ ℂ)) = eval x rhs
  rw [eval_map_algebraMap, rawTransform, aeval_homTransform d f le_rfl T hx',
    fact_eval f, eval_mul, eval_C, eval_prod]
  have hprod_roots : ((f.aroots ℂ).map fun w =>
      ((T.h : ℂ) * x - (T.b : ℂ)) / ((T.a : ℂ) - (T.c : ℂ) * x) - w).prod =
      ∏ ξ ∈ rootsOf f, (((T.h : ℂ) * x - (T.b : ℂ)) / ((T.a : ℂ) - (T.c : ℂ) * x) - ξ) := by
    change _ = (((f.aroots ℂ).toFinset.val).map _).prod
    rw [Multiset.toFinset_val, Multiset.dedup_eq_self.mpr hf.simple]
  rw [hprod_roots]
  have hcard : (rootsOf f).card = d := count_roots hf.simple
  have hpow : ((T.a : ℂ) - (T.c : ℂ) * x) ^ d =
      ∏ _ξ ∈ rootsOf f, ((T.a : ℂ) - (T.c : ℂ) * x) := by
    rw [Finset.prod_const, hcard]
  rw [hpow, ← mul_assoc, mul_comm (∏ _ξ ∈ rootsOf f, _), mul_assoc, ← Finset.prod_mul_distrib,
    mul_assoc, ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun ξ hξ => ?_
  have hden := root_denom_ne_zero hf hd hξ T
  simp only [eval_sub, eval_X, eval_C, Unimodular.act]
  field_simp
  ring

theorem rawTransform_props {f : P} (hf : Factor f) (hd : 2 ≤ f.natDegree) (T : Unimodular) :
    (rawTransform f T).natDegree = f.natDegree ∧
    ((rawTransform f T).leadingCoeff : ℂ) =
      (f.leadingCoeff : ℂ) * ∏ ξ ∈ rootsOf f, ((T.c : ℂ) * ξ + (T.h : ℂ)) ∧
    (rawTransform f T).leadingCoeff ≠ 0 ∧
    rootsOf (rawTransform f T) = (rootsOf f).image T.act := by
  have hmap := rawTransform_map_eq hf hd T
  let Lc : ℂ := (f.leadingCoeff : ℂ) * ∏ ξ ∈ rootsOf f, ((T.c : ℂ) * ξ + (T.h : ℂ))
  have hLc_ne : Lc ≠ 0 := by
    refine mul_ne_zero (lc_ne hf.irred.ne_zero) ?_
    exact Finset.prod_ne_zero_iff.mpr fun ξ hξ => root_denom_ne_zero hf hd hξ T
  have hmonic : (∏ ξ ∈ rootsOf f, (X - C (T.act ξ) : ℂ[X])).Monic :=
    monic_prod_of_monic _ _ fun ξ _ => monic_X_sub_C _
  have hprod_deg : (∏ ξ ∈ rootsOf f, (X - C (T.act ξ) : ℂ[X])).natDegree = f.natDegree := by
    rw [natDegree_prod_of_monic _ _ (fun ξ _ => monic_X_sub_C _)]
    simp [count_roots hf.simple]
  have hdeg : (rawTransform f T).natDegree = f.natDegree := by
    have h1 := congrArg Polynomial.natDegree hmap
    rw [natDegree_map_eq_of_injective (FaithfulSMul.algebraMap_injective ℤ ℂ),
      natDegree_C_mul hLc_ne, hprod_deg] at h1
    exact h1
  have hlc : ((rawTransform f T).leadingCoeff : ℂ) = Lc := by
    have h1 := congrArg Polynomial.leadingCoeff hmap
    rw [leadingCoeff_map_of_injective (FaithfulSMul.algebraMap_injective ℤ ℂ),
      leadingCoeff_mul, leadingCoeff_C, hmonic.leadingCoeff, mul_one] at h1
    exact h1
  have hlc_ne : (rawTransform f T).leadingCoeff ≠ 0 := by
    intro h0
    rw [h0, Int.cast_zero] at hlc
    exact hLc_ne hlc.symm
  have hne : rawTransform f T ≠ 0 := leadingCoeff_ne_zero.mp hlc_ne
  have hroots : rootsOf (rawTransform f T) = (rootsOf f).image T.act := by
    ext w
    rw [rootsOf, Multiset.mem_toFinset, mem_aroots, Finset.mem_image]
    constructor
    · rintro ⟨_, hw⟩
      have hev : eval w ((rawTransform f T).map (algebraMap ℤ ℂ)) = 0 := by
        rwa [eval_map_algebraMap]
      rw [hmap, eval_mul, eval_C, eval_prod] at hev
      have hzero := (mul_eq_zero.mp hev).resolve_left hLc_ne
      obtain ⟨ξ, hξ, hξw⟩ := Finset.prod_eq_zero_iff.mp hzero
      simp only [eval_sub, eval_X, eval_C, sub_eq_zero] at hξw
      exact ⟨ξ, hξ, hξw.symm⟩
    · rintro ⟨ξ, hξ, rfl⟩
      refine ⟨hne, ?_⟩
      rw [← eval_map_algebraMap, hmap, eval_mul, eval_C, eval_prod]
      have h0 : ∏ η ∈ rootsOf f, eval (T.act ξ) (X - C (T.act η)) = 0 :=
        Finset.prod_eq_zero hξ (by simp)
      rw [h0, mul_zero]
  exact ⟨hdeg, hlc, hlc_ne, hroots⟩

theorem rawTransform_irred {f : P} (hf : Factor f) (hd : 2 ≤ f.natDegree) (T : Unimodular) :
    Irreducible (rawTransform f T) := by
  obtain ⟨hdeg, _, hlc_ne, _⟩ := rawTransform_props hf hd T
  have hne : rawTransform f T ≠ 0 := leadingCoeff_ne_zero.mp hlc_ne
  refine ⟨?_, ?_⟩
  · intro hu
    have h0 := natDegree_eq_zero_of_isUnit hu
    omega
  · intro u v huv
    have hu0 : u ≠ 0 := fun h => hne (by rw [huv, h, zero_mul])
    have hv0 : v ≠ 0 := fun h => hne (by rw [huv, h, mul_zero])
    have hdeg_sum : u.natDegree + v.natDegree = f.natDegree := by
      rw [← natDegree_mul hu0 hv0, ← huv, hdeg]
    have hback : C (T.det ^ f.natDegree) * f =
        homTransform u.natDegree u T.inv * homTransform v.natDegree v T.inv := by
      rw [← homTransform_inv (n := f.natDegree) le_rfl T, ← rawTransform, huv,
        ← hdeg_sum, homTransform_mul le_rfl le_rfl T.inv]
    have hunit_det : IsUnit (C (T.det ^ f.natDegree) : P) := by
      apply isUnit_C.mpr
      apply isUnit_iff_exists_inv.mpr
      refine ⟨T.det ^ f.natDegree, ?_⟩
      rw [← mul_pow, show T.det * T.det = T.det ^ 2 by ring, T.det_sq, one_pow]
    have hirr' : Irreducible (C (T.det ^ f.natDegree) * f) :=
      (show Associated f (C (T.det ^ f.natDegree) * f) from
        ⟨hunit_det.unit, mul_comm _ _⟩).irreducible hf.irred
    have hhelper : ∀ w : P, w ∣ rawTransform f T →
        IsUnit (homTransform w.natDegree w T.inv) → IsUnit w := by
      intro w hwdvd hwunit
      obtain ⟨s, hs, hws⟩ := Polynomial.isUnit_iff.mp hwunit
      have hback_w : C (T.inv.det ^ w.natDegree) * w =
          C s * (C T.a - C T.c * X) ^ w.natDegree := by
        have h1 := homTransform_inv (n := w.natDegree) (p := w) le_rfl T.inv
        rw [T.inv_inv, ← hws, homTransform_C] at h1
        exact h1.symm
      have hdet_u : IsUnit (C (T.inv.det ^ w.natDegree) : P) := by
        apply isUnit_C.mpr
        apply isUnit_iff_exists_inv.mpr
        refine ⟨T.inv.det ^ w.natDegree, ?_⟩
        rw [← mul_pow, show T.inv.det * T.inv.det = T.inv.det ^ 2 by ring, T.inv_det, T.det_sq,
          one_pow]
      by_cases hc0 : T.c = 0
      · have ha_u : IsUnit T.a := by
          apply isUnit_iff_exists_inv.mpr
          refine ⟨T.det * T.h, ?_⟩
          have h1 : T.a * T.h = T.det := by unfold Unimodular.det; rw [hc0]; ring
          calc T.a * (T.det * T.h) = T.det * (T.a * T.h) := by ring
            _ = T.det ^ 2 := by rw [h1]; ring
            _ = 1 := T.det_sq
        have hpow_u : IsUnit ((C T.a - C T.c * X) ^ w.natDegree : P) := by
          rw [hc0, map_zero, zero_mul, sub_zero]
          exact (isUnit_C.mpr ha_u).pow _
        have hprod_u : IsUnit (C (T.inv.det ^ w.natDegree) * w) := by
          rw [hback_w]
          exact (isUnit_C.mpr hs).mul hpow_u
        exact isUnit_of_mul_isUnit_right hprod_u
      · by_cases hm0 : w.natDegree = 0
        · rw [hm0, pow_zero, pow_zero, map_one, one_mul, mul_one] at hback_w
          rw [hback_w]
          exact isUnit_C.mpr hs
        · exfalso
          have hlin_dvd : (C T.a - C T.c * X) ∣ rawTransform f T := by
            have h1 : (C T.a - C T.c * X) ∣ C (T.inv.det ^ w.natDegree) * w := by
              rw [hback_w]
              exact dvd_mul_of_dvd_right (dvd_pow_self _ hm0) _
            have h2 : C (T.inv.det ^ w.natDegree) * w ∣ w := by
              obtain ⟨k, hk⟩ := hdet_u.exists_left_inv
              refine ⟨k, ?_⟩
              calc w = (k * C (T.inv.det ^ w.natDegree)) * w := by rw [hk, one_mul]
                _ = C (T.inv.det ^ w.natDegree) * w * k := by ring
            exact h1.trans (h2.trans hwdvd)
          obtain ⟨q', hq'⟩ := hlin_dvd
          let x0 : ℂ := (T.a : ℂ) / (T.c : ℂ)
          have hcC : (T.c : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hc0
          have hax0 : (T.a : ℂ) - (T.c : ℂ) * x0 = 0 := by
            dsimp [x0]; field_simp; ring
          have heval0 : aeval x0 (rawTransform f T) = 0 := by
            rw [hq', map_mul, map_sub, map_mul, aeval_C, aeval_C, aeval_X,
              algebraMap_int_eq, Int.coe_castRingHom, hax0, zero_mul]
          have heval_sum : aeval x0 (rawTransform f T) =
              (f.leadingCoeff : ℂ) * (((T.det : ℂ) / (T.c : ℂ)) ^ f.natDegree) := by
            rw [rawTransform, homTransform, map_sum, Finset.sum_eq_single f.natDegree]
            · simp only [Nat.sub_self, pow_zero, mul_one, map_mul, map_pow, map_sub,
                aeval_C, aeval_X, algebraMap_int_eq, Int.coe_castRingHom, leadingCoeff]
              congr 1
              have : (T.h : ℂ) * x0 - (T.b : ℂ) = (T.det : ℂ) / (T.c : ℂ) := by
                dsimp [x0, Unimodular.det]; push_cast; field_simp
              rw [this]
            · intro i hi hne_i
              have hlt : i < f.natDegree := lt_of_le_of_ne (Nat.le_of_lt_succ (Finset.mem_range.mp hi)) hne_i
              have hpos : 0 < f.natDegree - i := Nat.sub_pos_of_lt hlt
              simp only [map_mul, map_pow, map_sub, aeval_C, aeval_X, algebraMap_int_eq,
                Int.coe_castRingHom, hax0, zero_pow hpos.ne', mul_zero]
            · intro hmem
              exact False.elim (hmem (Finset.mem_range.mpr (Nat.lt_succ_self _)))
          rw [heval_sum] at heval0
          have hne0 : (f.leadingCoeff : ℂ) * (((T.det : ℂ) / (T.c : ℂ)) ^ f.natDegree) ≠ 0 :=
            mul_ne_zero (lc_ne hf.irred.ne_zero)
              (pow_ne_zero _ (div_ne_zero (Int.cast_ne_zero.mpr T.det_ne_zero) hcC))
          exact hne0 heval0
    rcases hirr'.isUnit_or_isUnit hback with hu_u | hv_u
    · exact Or.inl (hhelper u ⟨v, huv⟩ hu_u)
    · exact Or.inr (hhelper v ⟨u, by rw [huv, mul_comm]⟩ hv_u)

theorem polyTransform_factor {f : P} (hf : Factor f) (hd : 2 ≤ f.natDegree) (T : Unimodular) :
    Factor (polyTransform f T) := by
  obtain ⟨hdeg, _, hlc_ne, _⟩ := rawTransform_props hf hd T
  have hirr := rawTransform_irred hf hd T
  unfold polyTransform
  split_ifs with hpos
  · exact ⟨hirr, by omega, hpos⟩
  · refine ⟨(Associated.neg_right_iff.mpr (Associated.refl _)).irreducible hirr,
      by rw [natDegree_neg]; omega, ?_⟩
    rw [leadingCoeff_neg, neg_pos]
    exact lt_of_le_of_ne (not_lt.mp hpos) hlc_ne

theorem polyTransform_natDegree {f : P} (hf : Factor f) (hd : 2 ≤ f.natDegree) (T : Unimodular) :
    (polyTransform f T).natDegree = f.natDegree := by
  obtain ⟨hdeg, _, _, _⟩ := rawTransform_props hf hd T
  unfold polyTransform
  split_ifs
  · exact hdeg
  · rw [natDegree_neg, hdeg]

theorem polyTransform_leadingCoeff_real {f : P} (hf : Factor f) (hd : 2 ≤ f.natDegree)
    (T : Unimodular) :
    ((polyTransform f T).leadingCoeff : ℝ) =
      (f.leadingCoeff : ℝ) * ∏ ξ ∈ rootsOf f, ‖(T.c : ℂ) * ξ + (T.h : ℂ)‖ := by
  obtain ⟨_, hlc, _, _⟩ := rawTransform_props hf hd T
  have hnorm := congrArg norm hlc
  rw [Complex.norm_intCast, norm_mul, Complex.norm_intCast,
    abs_of_pos (show (0 : ℝ) < f.leadingCoeff by exact_mod_cast hf.lead),
    norm_prod] at hnorm
  have hpos : (0 : ℝ) < (polyTransform f T).leadingCoeff := by
    exact_mod_cast (polyTransform_factor hf hd T).lead
  have habs : |((rawTransform f T).leadingCoeff : ℝ)| = ((polyTransform f T).leadingCoeff : ℝ) := by
    unfold polyTransform
    split_ifs with h
    · exact abs_of_pos (by exact_mod_cast h)
    · rw [leadingCoeff_neg, Int.cast_neg]
      exact abs_of_nonpos (by exact_mod_cast (not_lt.mp h))
  rw [← habs, hnorm]

theorem polyTransform_rootsOf {f : P} (hf : Factor f) (hd : 2 ≤ f.natDegree) (T : Unimodular) :
    rootsOf (polyTransform f T) = (rootsOf f).image T.act := by
  obtain ⟨_, _, _, hroots⟩ := rawTransform_props hf hd T
  unfold polyTransform
  split_ifs
  · exact hroots
  · have hneg : rootsOf (-rawTransform f T) = rootsOf (rawTransform f T) := by
      ext z
      simp only [rootsOf, Multiset.mem_toFinset, mem_aroots, neg_ne_zero, map_neg, neg_eq_zero]
    rw [hneg, hroots]

lemma act_injOn_roots {f : P} (hf : Factor f) (hd : 2 ≤ f.natDegree) (T : Unimodular) :
    Set.InjOn T.act (rootsOf f : Set ℂ) := by
  intro ξ hξ η hη heq
  have h1 := root_denom_ne_zero hf hd hξ T
  have h2 := root_denom_ne_zero hf hd hη T
  have hsub := T.act_sub h1 h2
  rw [heq, sub_self] at hsub
  have hnum : (T.det : ℂ) * (ξ - η) = 0 := by
    have hden : ((T.c : ℂ) * ξ + (T.h : ℂ)) * ((T.c : ℂ) * η + (T.h : ℂ)) ≠ 0 :=
      mul_ne_zero h1 h2
    exact (div_eq_zero_iff.mp hsub.symm).resolve_right hden
  exact sub_eq_zero.mp ((mul_eq_zero.mp hnum).resolve_left (Int.cast_ne_zero.mpr T.det_ne_zero))

/-! ### Odd-degree polynomials with exactly one real root and `m ≥ 1` conjugate pairs -/

/-- Setup of `BoundedQuotients.md` §1: an irreducible primitive polynomial `f ∈ ℤ[X]`
with positive leading coefficient, odd degree `d = 2m + 1 ≥ 3`, one real root `β`,
and `m` distinct upper-half-plane roots `α_i` together with their conjugates. -/
structure OddSingleReal (f : P) where
  factor : Factor f
  m : ℕ
  hm : 1 ≤ m
  deg_eq : f.natDegree = 2 * m + 1
  β : ℝ
  α : Fin m → ℂ
  α_im_pos : ∀ i : Fin m, 0 < (α i).im
  α_inj : Function.Injective α
  roots_eq : rootsOf f =
    insert (β : ℂ) ((Finset.univ.image α) ∪ (Finset.univ.image (fun i => conj (α i))))

namespace OddSingleReal

variable {f : P} (S : OddSingleReal f)

lemma deg_ge_three (S : OddSingleReal f) : 3 ≤ f.natDegree := by
  have := S.deg_eq; have := S.hm; omega
lemma deg_ge_two (S : OddSingleReal f) : 2 ≤ f.natDegree := by
  have := S.deg_eq; have := S.hm; omega
lemma deg_pos_real (S : OddSingleReal f) : (0 : ℝ) < (f.natDegree : ℝ) := by
  have := S.deg_eq; have := S.hm; exact_mod_cast (show 0 < f.natDegree by omega)
lemma deg_sub_two_pos (S : OddSingleReal f) : (0 : ℝ) < (f.natDegree : ℝ) - 2 := by
  have : (3 : ℝ) ≤ (f.natDegree : ℝ) := by exact_mod_cast S.deg_ge_three
  linarith

lemma beta_mem_roots : (S.β : ℂ) ∈ rootsOf f := by
  rw [S.roots_eq]
  exact Finset.mem_insert_self _ _

lemma alpha_mem_roots (i : Fin S.m) : S.α i ∈ rootsOf f := by
  rw [S.roots_eq]
  exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))

lemma conj_alpha_mem_roots (i : Fin S.m) : conj (S.α i) ∈ rootsOf f := by
  rw [S.roots_eq]
  exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))

lemma beta_irrational : Irrational S.β :=
  irrational_of_real_root S.factor S.deg_ge_two S.beta_mem_roots

lemma alpha_im_ne_zero (i : Fin S.m) : (S.α i).im ≠ 0 := (S.α_im_pos i).ne'

lemma beta_notMem_nonreal :
    (S.β : ℂ) ∉ (Finset.univ.image S.α) ∪ (Finset.univ.image (fun i => conj (S.α i))) := by
  intro h
  rcases Finset.mem_union.mp h with h1 | h2
  · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp h1
    have := congrArg Complex.im hi
    simp only [Complex.ofReal_im] at this
    linarith [S.α_im_pos i]
  · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp h2
    have := congrArg Complex.im hi
    simp only [Complex.ofReal_im, Complex.conj_im] at this
    linarith [S.α_im_pos i]

lemma disjoint_alpha_conj :
    Disjoint (Finset.univ.image S.α) (Finset.univ.image (fun i => conj (S.α i))) := by
  refine Finset.disjoint_left.mpr fun z h1 h2 => ?_
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h1
  obtain ⟨j, _, hj⟩ := Finset.mem_image.mp h2
  have := congrArg Complex.im hj
  rw [Complex.conj_im] at this
  linarith [S.α_im_pos i, S.α_im_pos j]

lemma conj_alpha_inj : Function.Injective (fun i : Fin S.m => conj (S.α i)) :=
  (starRingEnd ℂ).injective.comp S.α_inj

lemma sum_rootsOf {α : Type*} [AddCommMonoid α] (g : ℂ → α) :
    ∑ ξ ∈ rootsOf f, g ξ =
      g (S.β : ℂ) + ∑ i : Fin S.m, (g (S.α i) + g (conj (S.α i))) := by
  rw [S.roots_eq, Finset.sum_insert S.beta_notMem_nonreal,
    Finset.sum_union S.disjoint_alpha_conj,
    Finset.sum_image (fun i _ j _ h => S.α_inj h),
    Finset.sum_image (fun i _ j _ h => S.conj_alpha_inj h),
    ← Finset.sum_add_distrib]

lemma prod_rootsOf {α : Type*} [CommMonoid α] (g : ℂ → α) :
    ∏ ξ ∈ rootsOf f, g ξ =
      g (S.β : ℂ) * ∏ i : Fin S.m, (g (S.α i) * g (conj (S.α i))) := by
  rw [S.roots_eq, Finset.prod_insert S.beta_notMem_nonreal,
    Finset.prod_union S.disjoint_alpha_conj,
    Finset.prod_image (fun i _ j _ h => S.α_inj h),
    Finset.prod_image (fun i _ j _ h => S.conj_alpha_inj h),
    ← Finset.prod_mul_distrib]

lemma beta_ne_alpha (i : Fin S.m) : (S.β : ℂ) ≠ S.α i := by
  intro h
  have := congrArg Complex.im h
  simp only [Complex.ofReal_im] at this
  linarith [S.α_im_pos i]

lemma alpha_ne_conj_alpha (i j : Fin S.m) : S.α i ≠ conj (S.α j) := by
  intro h
  have := congrArg Complex.im h
  rw [Complex.conj_im] at this
  linarith [S.α_im_pos i, S.α_im_pos j]

lemma norm_deriv_beta :
    ‖aeval (S.β : ℂ) (derivative f)‖ =
      (f.leadingCoeff : ℝ) * ∏ i : Fin S.m, ‖(S.β : ℂ) - S.α i‖ ^ 2 := by
  have hmem : (S.β : ℂ) ∈ f.aroots ℂ := Multiset.mem_toFinset.mp S.beta_mem_roots
  rw [fact_deriv f (S.β : ℂ) hmem, norm_mul, Complex.norm_intCast,
    abs_of_pos (show (0 : ℝ) < f.leadingCoeff by exact_mod_cast S.factor.lead)]
  congr 1
  have hnodup := S.factor.simple
  have hnerase : ((f.aroots ℂ).erase (S.β : ℂ)).Nodup := hnodup.erase _
  have hset : ((f.aroots ℂ).erase (S.β : ℂ)).toFinset =
      (Finset.univ.image S.α) ∪ (Finset.univ.image (fun i => conj (S.α i))) := by
    ext z
    rw [Multiset.mem_toFinset, hnodup.mem_erase_iff]
    have hmem_iff : z ∈ f.aroots ℂ ↔ z ∈ rootsOf f := (Multiset.mem_toFinset).symm
    rw [hmem_iff, S.roots_eq, Finset.mem_insert]
    constructor
    · rintro ⟨hne, rfl | hz⟩
      · exact False.elim (hne rfl)
      · exact hz
    · intro hz
      refine ⟨?_, Or.inr hz⟩
      intro he
      exact S.beta_notMem_nonreal (he ▸ hz)
  have hprod : (((f.aroots ℂ).erase (S.β : ℂ)).map fun w => (S.β : ℂ) - w).prod =
      ∏ w ∈ ((Finset.univ.image S.α) ∪ (Finset.univ.image (fun i => conj (S.α i)))),
        ((S.β : ℂ) - w) := by
    rw [← hset]
    change _ = (((((f.aroots ℂ).erase (S.β : ℂ)).toFinset.val).map _).prod)
    rw [Multiset.toFinset_val, Multiset.dedup_eq_self.mpr hnerase]
  rw [hprod, norm_prod, Finset.prod_union S.disjoint_alpha_conj,
    Finset.prod_image (fun i _ j _ h => S.α_inj h),
    Finset.prod_image (fun i _ j _ h => S.conj_alpha_inj h),
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  have hc : ‖(S.β : ℂ) - conj (S.α i)‖ = ‖(S.β : ℂ) - S.α i‖ := by
    have he : (S.β : ℂ) - conj (S.α i) = conj ((S.β : ℂ) - S.α i) := by simp
    rw [he, Complex.norm_conj]
  rw [hc, sq]

lemma norm_deriv_beta_pos : 0 < ‖aeval (S.β : ℂ) (derivative f)‖ := by
  rw [S.norm_deriv_beta]
  refine mul_pos (by exact_mod_cast S.factor.lead) ?_
  exact Finset.prod_pos fun i _ => pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (S.beta_ne_alpha i))) 2

/-- Admissibility: `T β ∉ [0, 1]`. -/
def Admissible (T : Unimodular) : Prop := T.actR S.β ∉ ChebUnit.I

lemma admissible_iff_avoid (T : Unimodular) :
    S.Admissible T ↔ ∀ x ∈ ChebUnit.I, aeval (x : ℂ) (polyTransform f T) ≠ 0 := by
  have hfac := polyTransform_factor S.factor S.deg_ge_two T
  have hroots := polyTransform_rootsOf S.factor S.deg_ge_two T
  constructor
  · intro hadm x hx heval
    have hmem : (x : ℂ) ∈ rootsOf (polyTransform f T) :=
      Multiset.mem_toFinset.mpr (mem_aroots.mpr ⟨hfac.irred.ne_zero, heval⟩)
    rw [hroots, Finset.mem_image] at hmem
    obtain ⟨ξ, hξ, hξx⟩ := hmem
    rw [S.roots_eq, Finset.mem_insert, Finset.mem_union] at hξ
    rcases hξ with rfl | h1 | h2
    · rw [T.act_ofReal] at hξx
      have : T.actR S.β = x := Complex.ofReal_injective hξx
      exact hadm (this ▸ hx)
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h1
      have him := T.act_im_ne_zero (root_denom_ne_zero S.factor S.deg_ge_two (S.alpha_mem_roots i) T)
        (S.alpha_im_ne_zero i)
      rw [hξx, Complex.ofReal_im] at him
      exact him rfl
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h2
      have him_c : (conj (S.α i)).im ≠ 0 := by
        rw [Complex.conj_im]; exact neg_ne_zero.mpr (S.alpha_im_ne_zero i)
      have him := T.act_im_ne_zero
        (root_denom_ne_zero S.factor S.deg_ge_two (S.conj_alpha_mem_roots i) T) him_c
      rw [hξx, Complex.ofReal_im] at him
      exact him rfl
  · intro havoid hmemI
    have hmem : (T.actR S.β : ℂ) ∈ rootsOf (polyTransform f T) := by
      rw [hroots, ← T.act_ofReal]
      exact Finset.mem_image_of_mem _ S.beta_mem_roots
    have hev := (mem_aroots.mp (Multiset.mem_toFinset.mp hmem)).2
    exact havoid (T.actR S.β) hmemI hev

end OddSingleReal

/-! ### Exact quantities `M_ξ`, `L_ξ`, `A`, `B`, `Y`, `E`, `Ψ`, `c_f` and equations (5)-(8) -/

/-- `M_ξ = |c ξ + h| / ‖u (T ξ)‖`. -/
def M_val (T : Unimodular) (ξ : ℂ) : ℝ :=
  ‖(T.c : ℂ) * ξ + (T.h : ℂ)‖ / ‖u (T.act ξ)‖

/-- `L_ξ = |a ξ + b| + |(a - c) ξ + (b - h)|`. -/
def L_val (T : Unimodular) (ξ : ℂ) : ℝ :=
  ‖(T.a : ℂ) * ξ + (T.b : ℂ)‖ +
    ‖((T.a - T.c : ℤ) : ℂ) * ξ + ((T.b - T.h : ℤ) : ℂ)‖

/-- Endpoint form `A(T) = |a β + b|`. -/
def A_val (β : ℝ) (T : Unimodular) : ℝ :=
  |(T.a : ℝ) * β + (T.b : ℝ)|

/-- Endpoint form `B(T) = |(a - c) β + (b - h)|`. -/
def B_val (β : ℝ) (T : Unimodular) : ℝ :=
  |((T.a - T.c : ℤ) : ℝ) * β + ((T.b - T.h : ℤ) : ℝ)|

/-- `Y(T) = exp(d * H(P_T))`. -/
def Y_val (f : P) (T : Unimodular) : ℝ :=
  exp ((f.natDegree : ℝ) * SweepHeight.H (polyTransform f T))

/-- `E(T) = exp((d^2 / 2) * S(P_T))`. -/
def E_val (f : P) (T : Unimodular) : ℝ :=
  exp (((f.natDegree : ℝ) ^ 2 / 2) * CubicKernel.self (polyTransform f T))

/-- `Ψ(T) = E(T) * Y(T)^(1 / (d - 2))`. -/
def Psi_val (f : P) (T : Unimodular) : ℝ :=
  E_val f T * (Y_val f T) ^ (1 / ((f.natDegree : ℝ) - 2))

lemma Y_val_pos (f : P) (T : Unimodular) : 0 < Y_val f T := exp_pos _
lemma E_val_pos (f : P) (T : Unimodular) : 0 < E_val f T := exp_pos _
lemma Psi_val_pos (f : P) (T : Unimodular) : 0 < Psi_val f T :=
  mul_pos (E_val_pos f T) (rpow_pos_of_pos (Y_val_pos f T) _)

/-- Exact identity relating `Ψ(T)` to the exponential in (3). -/
theorem Psi_val_eq_exp (f : P) (T : Unimodular) :
    Psi_val f T =
      exp (((f.natDegree : ℝ) ^ 2 / 2) * CubicKernel.self (polyTransform f T) +
        ((f.natDegree : ℝ) / ((f.natDegree : ℝ) - 2)) * SweepHeight.H (polyTransform f T)) := by
  unfold Psi_val E_val Y_val
  rw [← Real.exp_mul, ← Real.exp_add]
  congr 1
  ring

/-- Explicit constant `c_f = 2 * a_0^d * (∏ i, ‖β - α_i‖^2) * (∏ i, ∏ j, ‖α_i - conj α_j‖^2)`. -/
def cf {f : P} (S : OddSingleReal f) : ℝ :=
  2 * (f.leadingCoeff : ℝ) ^ f.natDegree *
    (∏ i : Fin S.m, ‖(S.β : ℂ) - S.α i‖ ^ 2) *
    (∏ i : Fin S.m, ∏ j : Fin S.m, ‖S.α i - conj (S.α j)‖ ^ 2)

theorem cf_pos {f : P} (S : OddSingleReal f) : 0 < cf S := by
  unfold cf
  have ha : (0 : ℝ) < (f.leadingCoeff : ℝ) := by exact_mod_cast S.factor.lead
  have h1 : 0 < ∏ i : Fin S.m, ‖(S.β : ℂ) - S.α i‖ ^ 2 :=
    Finset.prod_pos fun i _ => pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (S.beta_ne_alpha i))) 2
  have h2 : 0 < ∏ i : Fin S.m, ∏ j : Fin S.m, ‖S.α i - conj (S.α j)‖ ^ 2 :=
    Finset.prod_pos fun i _ => Finset.prod_pos fun j _ =>
      pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (S.alpha_ne_conj_alpha i j))) 2
  exact mul_pos (mul_pos (mul_pos two_pos (pow_pos ha _)) h1) h2

lemma M_val_pos (T : Unimodular) {ξ : ℂ} (hden : (T.c : ℂ) * ξ + (T.h : ℂ) ≠ 0) :
    0 < M_val T ξ :=
  div_pos (norm_pos_iff.mpr hden) (norm_pos_iff.mpr (u_ne _))

lemma M_val_conj (T : Unimodular) {ξ : ℂ} (hden : (T.c : ℂ) * ξ + (T.h : ℂ) ≠ 0)
    (him : ξ.im ≠ 0) : M_val T (conj ξ) = M_val T ξ := by
  unfold M_val
  rw [T.denom_conj_norm, T.act_conj, u_conj_of_im_ne_zero (T.act_im_ne_zero hden him),
    Complex.norm_conj]

/-- Focal identity (6a): `M_ξ = L_ξ + √(L_ξ^2 - |c ξ + h|^2)`. -/
theorem M_val_eq_L_add_sqrt (T : Unimodular) {ξ : ℂ} (hden : (T.c : ℂ) * ξ + (T.h : ℂ) ≠ 0) :
    M_val T ξ =
      L_val T ξ + Real.sqrt ((L_val T ξ) ^ 2 - ‖(T.c : ℂ) * ξ + (T.h : ℂ)‖ ^ 2) := by
  set Cξ : ℝ := ‖(T.c : ℂ) * ξ + (T.h : ℂ)‖
  set r : ℝ := ‖u (T.act ξ)‖
  have hC : 0 < Cξ := norm_pos_iff.mpr hden
  have hr : 0 < r := norm_pos_iff.mpr (u_ne (T.act ξ))
  have hr1 : r ≤ 1 := u_le (T.act ξ)
  have hell := ChebBernstein.ellipse (u_ne (T.act ξ))
  rw [J_u] at hell
  have h1 : Cξ * ‖T.act ξ‖ = ‖(T.a : ℂ) * ξ + (T.b : ℂ)‖ := by
    dsimp [Cξ, Unimodular.act]
    rw [norm_div, mul_div_cancel₀ _ hC.ne']
  have h2 : Cξ * ‖T.act ξ - 1‖ =
      ‖((T.a - T.c : ℤ) : ℂ) * ξ + ((T.b - T.h : ℤ) : ℂ)‖ := by
    have hsub : T.act ξ - 1 =
        (((T.a - T.c : ℤ) : ℂ) * ξ + ((T.b - T.h : ℤ) : ℂ)) / ((T.c : ℂ) * ξ + (T.h : ℂ)) := by
      apply mul_right_cancel₀ hden
      unfold Unimodular.act
      rw [sub_mul, one_mul, div_mul_cancel₀ _ hden, div_mul_cancel₀ _ hden]
      push_cast
      ring
    dsimp [Cξ]
    rw [hsub, norm_div, mul_div_cancel₀ _ hC.ne']
  have hL : 2 * L_val T ξ = Cξ * r + M_val T ξ := by
    have hm := congrArg (fun t => 2 * Cξ * t) hell
    unfold L_val M_val
    rw [← h1, ← h2]
    have : 2 * Cξ * ((r + r⁻¹) / 2) = Cξ * r + Cξ / r := by field_simp
    linarith
  have hML : 0 ≤ M_val T ξ - L_val T ξ := by
    have hrinv : r ≤ r⁻¹ := by
      rw [← one_div, le_div_iff₀ hr]
      nlinarith
    have hsub : 2 * (M_val T ξ - L_val T ξ) = Cξ * (r⁻¹ - r) := by
      have : M_val T ξ = Cξ * r⁻¹ := by unfold M_val; rw [div_eq_mul_inv]
      linarith
    nlinarith
  have hsq : (M_val T ξ - L_val T ξ) ^ 2 = (L_val T ξ) ^ 2 - Cξ ^ 2 := by
    have hprod : Cξ * r * M_val T ξ = Cξ ^ 2 := by
      calc Cξ * r * M_val T ξ = Cξ * (r * (Cξ / r)) := by unfold M_val; ring
        _ = Cξ * Cξ := by rw [mul_div_cancel₀ _ hr.ne']
        _ = Cξ ^ 2 := by ring
    linear_combination -hprod - M_val T ξ * hL
  have hsqrt : Real.sqrt ((L_val T ξ) ^ 2 - Cξ ^ 2) = M_val T ξ - L_val T ξ := by
    rw [← hsq, Real.sqrt_sq hML]
  linarith

lemma L_val_le_M_val (T : Unimodular) {ξ : ℂ} (hden : (T.c : ℂ) * ξ + (T.h : ℂ) ≠ 0) :
    L_val T ξ ≤ M_val T ξ := by
  rw [M_val_eq_L_add_sqrt T hden]
  linarith [Real.sqrt_nonneg ((L_val T ξ) ^ 2 - ‖(T.c : ℂ) * ξ + (T.h : ℂ)‖ ^ 2)]

lemma M_val_le_two_L_val (T : Unimodular) {ξ : ℂ} (hden : (T.c : ℂ) * ξ + (T.h : ℂ) ≠ 0) :
    M_val T ξ ≤ 2 * L_val T ξ := by
  rw [M_val_eq_L_add_sqrt T hden]
  have hL_nn : 0 ≤ L_val T ξ := add_nonneg (norm_nonneg _) (norm_nonneg _)
  have hsq : Real.sqrt ((L_val T ξ) ^ 2 - ‖(T.c : ℂ) * ξ + (T.h : ℂ)‖ ^ 2) ≤ L_val T ξ := by
    rw [Real.sqrt_le_left hL_nn]
    linarith [sq_nonneg ‖(T.c : ℂ) * ξ + (T.h : ℂ)‖]
  linarith

/-- Real-root exact formula (6b): `M_β = (√A + √B)^2` when `T β ∉ [0, 1]`. -/
theorem M_val_beta_eq (T : Unimodular) {β : ℝ} (hden : (T.c : ℝ) * β + (T.h : ℝ) ≠ 0)
    (hadm : T.actR β ∉ ChebUnit.I) :
    M_val T (β : ℂ) = (Real.sqrt (A_val β T) + Real.sqrt (B_val β T)) ^ 2 := by
  have hdenC : (T.c : ℂ) * (β : ℂ) + (T.h : ℂ) ≠ 0 := by
    intro h0
    apply hden
    exact Complex.ofReal_injective (by simpa using h0)
  rw [M_val_eq_L_add_sqrt T hdenC]
  set u1 : ℝ := (T.a : ℝ) * β + (T.b : ℝ)
  set u2 : ℝ := ((T.a - T.c : ℤ) : ℝ) * β + ((T.b - T.h : ℤ) : ℝ)
  set d : ℝ := (T.c : ℝ) * β + (T.h : ℝ)
  have hL : L_val T (β : ℂ) = A_val β T + B_val β T := by
    unfold L_val A_val B_val
    have h1 : (T.a : ℂ) * (β : ℂ) + (T.b : ℂ) = (u1 : ℂ) := by dsimp [u1]; push_cast; ring
    have h2 : ((T.a - T.c : ℤ) : ℂ) * (β : ℂ) + ((T.b - T.h : ℤ) : ℂ) = (u2 : ℂ) := by
      dsimp [u2]; push_cast; ring
    rw [h1, h2, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
  have hd_norm : ‖(T.c : ℂ) * (β : ℂ) + (T.h : ℂ)‖ = |d| := by
    have : (T.c : ℂ) * (β : ℂ) + (T.h : ℂ) = (d : ℂ) := by dsimp [d]; push_cast; ring
    rw [this, Complex.norm_real, Real.norm_eq_abs]
  have hsub : u1 - u2 = d := by dsimp [u1, u2, d]; push_cast; ring
  have hprod_pos : 0 < u1 * u2 := by
    have h1 : T.actR β = u1 / d := rfl
    have h2 : T.actR β - 1 = u2 / d := by
      rw [h1]; field_simp; linarith
    have hmul : (T.actR β) * (T.actR β - 1) = (u1 * u2) / d ^ 2 := by
      rw [h2, h1]; ring
    have hgt : 0 < (T.actR β) * (T.actR β - 1) := by
      by_cases hneg : T.actR β < 0
      · nlinarith
      · have hgt1 : 1 < T.actR β := by
          by_contra hle
          exact hadm ⟨not_lt.mp hneg, not_lt.mp hle⟩
        nlinarith
    have hd2 : 0 < d ^ 2 := sq_pos_of_ne_zero hden
    rw [hmul, div_pos_iff_of_pos_right hd2] at hgt
    exact hgt
  have hd_sq : |d| ^ 2 = (A_val β T - B_val β T) ^ 2 := by
    rw [sq_abs, ← hsub]
    have hab : u1 * u2 = A_val β T * B_val β T := by
      unfold A_val B_val
      rw [← abs_mul, abs_of_pos hprod_pos]
    have h1 : u1 ^ 2 = (A_val β T) ^ 2 := by unfold A_val; rw [sq_abs]
    have h2 : u2 ^ 2 = (B_val β T) ^ 2 := by unfold B_val; rw [sq_abs]
    nlinarith
  have hdiff : (L_val T (β : ℂ)) ^ 2 - ‖(T.c : ℂ) * (β : ℂ) + (T.h : ℂ)‖ ^ 2 =
      4 * (A_val β T * B_val β T) := by
    rw [hL, hd_norm, hd_sq]
    ring
  have hA_nn : 0 ≤ A_val β T := abs_nonneg _
  have hB_nn : 0 ≤ B_val β T := abs_nonneg _
  rw [hdiff, hL, Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)],
    Real.sqrt_mul hA_nn]
  have hsqA := Real.sq_sqrt hA_nn
  have hsqB := Real.sq_sqrt hB_nn
  nlinarith

/-- Determinant inequality: `1 ≤ Q(T) * (A + B)`. -/
theorem one_le_Q_mul_A_add_B (β : ℝ) (T : Unimodular) :
    1 ≤ T.Q * (A_val β T + B_val β T) := by
  have hid : (T.a : ℝ) * (((T.a - T.c : ℤ) : ℝ) * β + ((T.b - T.h : ℤ) : ℝ)) -
      ((T.a - T.c : ℤ) : ℝ) * ((T.a : ℝ) * β + (T.b : ℝ)) = -(T.det : ℝ) := by
    unfold Unimodular.det
    push_cast
    ring
  have h1 : (1 : ℝ) = |-(T.det : ℝ)| := by rw [abs_neg, T.abs_det_real]
  rw [h1, ← hid]
  have htri := abs_sub
    ((T.a : ℝ) * (((T.a - T.c : ℤ) : ℝ) * β + ((T.b - T.h : ℤ) : ℝ)))
    (((T.a - T.c : ℤ) : ℝ) * ((T.a : ℝ) * β + (T.b : ℝ)))
  rw [abs_mul, abs_mul] at htri
  have haQ : |(T.a : ℝ)| ≤ T.Q := le_max_left _ _
  have hacQ : |((T.a - T.c : ℤ) : ℝ)| ≤ T.Q := le_max_right _ _
  unfold A_val B_val
  have hA := abs_nonneg ((T.a : ℝ) * β + (T.b : ℝ))
  have hB := abs_nonneg (((T.a - T.c : ℤ) : ℝ) * β + ((T.b - T.h : ℤ) : ℝ))
  nlinarith

theorem inv_two_Q_le_max_A_B (β : ℝ) (T : Unimodular) :
    1 / (2 * T.Q) ≤ max (A_val β T) (B_val β T) := by
  have h1 := one_le_Q_mul_A_add_B β T
  have h2 : A_val β T + B_val β T ≤ 2 * max (A_val β T) (B_val β T) := by
    linarith [le_max_left (A_val β T) (B_val β T), le_max_right (A_val β T) (B_val β T)]
  have hQ : 0 < 2 * T.Q := by linarith [T.Q_pos]
  rw [div_le_iff₀ hQ]
  nlinarith [T.Q_pos]

/-- Linear-form comparability `M_ξ ≍_ξ N` for any fixed nonreal `ξ`. -/
theorem M_val_nonreal_bounds {ξ : ℂ} (him : ξ.im ≠ 0) (T : Unimodular) :
    (1 / (1 + (‖ξ‖ + 1) / |ξ.im|)) * T.N ≤ M_val T ξ ∧
    M_val T ξ ≤ 6 * (‖ξ‖ + 1) * T.N := by
  have him_pos : 0 < |ξ.im| := abs_pos.mpr him
  have hden : (T.c : ℂ) * ξ + (T.h : ℂ) ≠ 0 := by
    intro h0
    have him0 := congrArg Complex.im h0
    simp only [Complex.add_im, Complex.mul_im, Complex.intCast_re, Complex.intCast_im,
      zero_mul, add_zero, Complex.zero_im] at him0
    have hc0 : T.c = 0 := Int.cast_eq_zero.mp ((mul_eq_zero.mp him0).resolve_right him)
    rw [hc0, Int.cast_zero, zero_mul, zero_add] at h0
    have hh0 : T.h = 0 := Int.cast_eq_zero.mp h0
    have := T.det_ne_zero
    unfold Unimodular.det at this
    rw [hc0, hh0] at this
    simp at this
  have hlin_lo (u v : ℝ) : max |u| |v| ≤ (1 + (‖ξ‖ + 1) / |ξ.im|) * ‖(u : ℂ) * ξ + (v : ℂ)‖ := by
    set w : ℂ := (u : ℂ) * ξ + (v : ℂ)
    have hu : |u| * |ξ.im| ≤ ‖w‖ := by
      have himw : w.im = u * ξ.im := by
        simp [w]
      calc |u| * |ξ.im| = |u * ξ.im| := (abs_mul _ _).symm
        _ = |w.im| := by rw [himw]
        _ ≤ ‖w‖ := Complex.abs_im_le_norm w
    have hu' : |u| ≤ ‖w‖ / |ξ.im| := (le_div_iff₀ him_pos).mpr hu
    have hv : |v| ≤ ‖w‖ + |u| * ‖ξ‖ := by
      have hev : (v : ℂ) = w - (u : ℂ) * ξ := by dsimp [w]; ring
      calc |v| = ‖(v : ℂ)‖ := by rw [Complex.norm_real, Real.norm_eq_abs]
        _ = ‖w - (u : ℂ) * ξ‖ := by rw [hev]
        _ ≤ ‖w‖ + ‖(u : ℂ) * ξ‖ := norm_sub_le _ _
        _ = ‖w‖ + |u| * ‖ξ‖ := by rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hv' : |v| ≤ (1 + ‖ξ‖ / |ξ.im|) * ‖w‖ := by
      have hmul : |u| * ‖ξ‖ ≤ (‖w‖ / |ξ.im|) * ‖ξ‖ :=
        mul_le_mul_of_nonneg_right hu' (norm_nonneg _)
      have heq : ‖w‖ + (‖w‖ / |ξ.im|) * ‖ξ‖ = (1 + ‖ξ‖ / |ξ.im|) * ‖w‖ := by ring
      linarith
    have hu'' : |u| ≤ (1 + (‖ξ‖ + 1) / |ξ.im|) * ‖w‖ := by
      have : ‖w‖ / |ξ.im| ≤ (1 + (‖ξ‖ + 1) / |ξ.im|) * ‖w‖ := by
        have h1 : 1 / |ξ.im| ≤ 1 + (‖ξ‖ + 1) / |ξ.im| := by
          have : 0 ≤ ‖ξ‖ / |ξ.im| := by positivity
          have : (‖ξ‖ + 1) / |ξ.im| = ‖ξ‖ / |ξ.im| + 1 / |ξ.im| := add_div _ _ _
          linarith
        have h2 := mul_le_mul_of_nonneg_right h1 (norm_nonneg w)
        simpa [one_div, div_eq_inv_mul, mul_comm] using h2
      exact hu'.trans this
    have hv'' : |v| ≤ (1 + (‖ξ‖ + 1) / |ξ.im|) * ‖w‖ := by
      refine hv'.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
      have : ‖ξ‖ / |ξ.im| ≤ (‖ξ‖ + 1) / |ξ.im| :=
        div_le_div_of_nonneg_right (by linarith) him_pos.le
      linarith
    exact max_le hu'' hv''
  have hlin_hi (u v : ℝ) : ‖(u : ℂ) * ξ + (v : ℂ)‖ ≤ (‖ξ‖ + 1) * max |u| |v| := by
    calc ‖(u : ℂ) * ξ + (v : ℂ)‖
        ≤ ‖(u : ℂ) * ξ‖ + ‖(v : ℂ)‖ := norm_add_le _ _
      _ = |u| * ‖ξ‖ + |v| := by
          rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
      _ ≤ max |u| |v| * ‖ξ‖ + max |u| |v| := by
          gcongr
          · exact le_max_left _ _
          · exact le_max_right _ _
      _ = (‖ξ‖ + 1) * max |u| |v| := by ring
  constructor
  · set K : ℝ := 1 + (‖ξ‖ + 1) / |ξ.im|
    have hK_pos : 0 < K := by dsimp [K]; positivity
    have h1 := hlin_lo (T.a : ℝ) (T.b : ℝ)
    have h2 := hlin_lo (((T.a - T.c : ℤ) : ℝ)) (((T.b - T.h : ℤ) : ℝ))
    have hc_le : |(T.c : ℝ)| ≤ max |(T.a : ℝ)| |(T.b : ℝ)| +
        max |((T.a - T.c : ℤ) : ℝ)| |((T.b - T.h : ℤ) : ℝ)| := by
      have htr : |(T.c : ℝ)| ≤ |(T.a : ℝ)| + |((T.a - T.c : ℤ) : ℝ)| := by
        rw [Int.cast_sub]
        have : (T.c : ℝ) = (T.a : ℝ) - ((T.a : ℝ) - (T.c : ℝ)) := by ring
        conv_lhs => rw [this]
        exact abs_sub _ _
      linarith [le_max_left |(T.a : ℝ)| |(T.b : ℝ)|,
        le_max_left |((T.a - T.c : ℤ) : ℝ)| |((T.b - T.h : ℤ) : ℝ)|]
    have hh_le : |(T.h : ℝ)| ≤ max |(T.a : ℝ)| |(T.b : ℝ)| +
        max |((T.a - T.c : ℤ) : ℝ)| |((T.b - T.h : ℤ) : ℝ)| := by
      have htr : |(T.h : ℝ)| ≤ |(T.b : ℝ)| + |((T.b - T.h : ℤ) : ℝ)| := by
        rw [Int.cast_sub]
        have : (T.h : ℝ) = (T.b : ℝ) - ((T.b : ℝ) - (T.h : ℝ)) := by ring
        conv_lhs => rw [this]
        exact abs_sub _ _
      linarith [le_max_right |(T.a : ℝ)| |(T.b : ℝ)|,
        le_max_right |((T.a - T.c : ℤ) : ℝ)| |((T.b - T.h : ℤ) : ℝ)|]
    have hN_le : T.N ≤ max |(T.a : ℝ)| |(T.b : ℝ)| +
        max |((T.a - T.c : ℤ) : ℝ)| |((T.b - T.h : ℤ) : ℝ)| := by
      unfold Unimodular.N
      refine max_le ?_ (max_le hc_le hh_le)
      linarith [le_max_left |((T.a - T.c : ℤ) : ℝ)| |((T.b - T.h : ℤ) : ℝ)|,
        abs_nonneg ((T.a - T.c : ℤ) : ℝ)]
    have hKL : T.N ≤ K * L_val T ξ := by
      unfold L_val
      have hcast1 : ((T.a : ℝ) : ℂ) * ξ + ((T.b : ℝ) : ℂ) = (T.a : ℂ) * ξ + (T.b : ℂ) := by
        push_cast; rfl
      have hcast2 : ((((T.a - T.c : ℤ) : ℝ) : ℂ)) * ξ + ((((T.b - T.h : ℤ) : ℝ) : ℂ)) =
          ((T.a - T.c : ℤ) : ℂ) * ξ + ((T.b - T.h : ℤ) : ℂ) := by
        push_cast; rfl
      rw [hcast1] at h1
      rw [hcast2] at h2
      linarith
    have hdiv : (1 / K) * T.N ≤ L_val T ξ := by
      rw [one_div_mul_eq_div, div_le_iff₀ hK_pos]
      linarith
    exact hdiv.trans (L_val_le_M_val T hden)
  · have h1 := hlin_hi (T.a : ℝ) (T.b : ℝ)
    have h2 := hlin_hi (((T.a - T.c : ℤ) : ℝ)) (((T.b - T.h : ℤ) : ℝ))
    have hcast1 : ((T.a : ℝ) : ℂ) * ξ + ((T.b : ℝ) : ℂ) = (T.a : ℂ) * ξ + (T.b : ℂ) := by
      push_cast; rfl
    have hcast2 : ((((T.a - T.c : ℤ) : ℝ) : ℂ)) * ξ + ((((T.b - T.h : ℤ) : ℝ) : ℂ)) =
        ((T.a - T.c : ℤ) : ℂ) * ξ + ((T.b - T.h : ℤ) : ℂ) := by
      push_cast; rfl
    rw [hcast1] at h1
    rw [hcast2] at h2
    have hm1 : max |(T.a : ℝ)| |(T.b : ℝ)| ≤ T.N := le_max_left _ _
    have hm2 : max |((T.a - T.c : ℤ) : ℝ)| |((T.b - T.h : ℤ) : ℝ)| ≤ 2 * T.N := by
      have ha : |(T.a : ℝ)| ≤ T.N := (le_max_left _ _).trans (le_max_left _ _)
      have hb : |(T.b : ℝ)| ≤ T.N := (le_max_right _ _).trans (le_max_left _ _)
      have hc : |(T.c : ℝ)| ≤ T.N := (le_max_left _ _).trans (le_max_right _ _)
      have hh : |(T.h : ℝ)| ≤ T.N := (le_max_right _ _).trans (le_max_right _ _)
      refine max_le ?_ ?_
      · rw [Int.cast_sub]; exact (abs_sub _ _).trans (by linarith)
      · rw [Int.cast_sub]; exact (abs_sub _ _).trans (by linarith)
    have hL_le : L_val T ξ ≤ 3 * (‖ξ‖ + 1) * T.N := by
      unfold L_val
      have hξp : 0 ≤ ‖ξ‖ + 1 := by positivity
      nlinarith
    exact (M_val_le_two_L_val T hden).trans (by linarith)

/-! ### Exact identities (5) for `Y(T)` and `E(T)` linked to `SweepHeight.H` and `CubicKernel.self` -/

/-- Exact product formula (5a): `Y(T) = a_0 * ∏_{ξ ∈ rootsOf f} M_ξ`. -/
theorem Y_val_eq_prod {f : P} (S : OddSingleReal f) (T : Unimodular) :
    Y_val f T = (f.leadingCoeff : ℝ) * ∏ ξ ∈ rootsOf f, M_val T ξ := by
  have hdeg := polyTransform_natDegree S.factor S.deg_ge_two T
  have hlc := polyTransform_leadingCoeff_real S.factor S.deg_ge_two T
  have hroots := polyTransform_rootsOf S.factor S.deg_ge_two T
  have hinj := act_injOn_roots S.factor S.deg_ge_two T
  have hfac := polyTransform_factor S.factor S.deg_ge_two T
  have ha0 : (0 : ℝ) < (f.leadingCoeff : ℝ) := by exact_mod_cast S.factor.lead
  have hprod_pos : ∀ ξ ∈ rootsOf f, 0 < ‖(T.c : ℂ) * ξ + (T.h : ℂ)‖ := fun ξ hξ =>
    norm_pos_iff.mpr (root_denom_ne_zero S.factor S.deg_ge_two hξ T)
  have hM_pos : ∀ ξ ∈ rootsOf f, 0 < M_val T ξ := fun ξ hξ =>
    M_val_pos T (root_denom_ne_zero S.factor S.deg_ge_two hξ T)
  have hH : (f.natDegree : ℝ) * SweepHeight.H (polyTransform f T) =
      Real.log ((f.leadingCoeff : ℝ) * ∏ ξ ∈ rootsOf f, M_val T ξ) := by
    rw [SweepHeight.H, hdeg, mul_div_cancel₀ _ S.deg_pos_real.ne']
    rw [logLead, Complex.norm_intCast,
      abs_of_pos (show (0 : ℝ) < (polyTransform f T).leadingCoeff by exact_mod_cast hfac.lead),
      hlc, hroots, Finset.sum_image hinj]
    rw [Real.log_mul ha0.ne' (Finset.prod_pos hprod_pos).ne',
      Real.log_mul ha0.ne' (Finset.prod_pos hM_pos).ne',
      Real.log_prod (fun ξ hξ => (hprod_pos ξ hξ).ne'),
      Real.log_prod (fun ξ hξ => (hM_pos ξ hξ).ne'),
      add_assoc, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun ξ hξ => ?_
    unfold G M_val
    rw [Real.log_div (hprod_pos ξ hξ).ne' (norm_pos_iff.mpr (u_ne _)).ne']
    ring
  unfold Y_val
  rw [hH, Real.exp_log (mul_pos ha0 (Finset.prod_pos hM_pos))]

/-- Split form of `Y(T)` into real root and conjugate pairs. -/
theorem Y_val_split {f : P} (S : OddSingleReal f) (T : Unimodular) :
    Y_val f T = (f.leadingCoeff : ℝ) * M_val T (S.β : ℂ) *
      ∏ i : Fin S.m, (M_val T (S.α i)) ^ 2 := by
  rw [Y_val_eq_prod S T, S.prod_rootsOf, mul_assoc]
  congr 2
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [M_val_conj T (root_denom_ne_zero S.factor S.deg_ge_two (S.alpha_mem_roots i) T)
    (S.alpha_im_ne_zero i), sq]

/-- Exact disk product formula (5b):
`E(T) = 2^(-d^2) * Y(T)^d * ∏_{ξ, η ∈ rootsOf f} ‖1 - u(T ξ) * u(T η)‖`. -/
theorem E_val_eq_disk_prod {f : P} (S : OddSingleReal f) {T : Unimodular}
    (hadm : S.Admissible T) :
    E_val f T =
      ((2 : ℝ) ^ (f.natDegree ^ 2))⁻¹ * (Y_val f T) ^ f.natDegree *
        ∏ ξ ∈ rootsOf f, ∏ η ∈ rootsOf f, ‖1 - u (T.act ξ) * u (T.act η)‖ := by
  have hfac := polyTransform_factor S.factor S.deg_ge_two T
  have hdeg := polyTransform_natDegree S.factor S.deg_ge_two T
  have hroots := polyTransform_rootsOf S.factor S.deg_ge_two T
  have hinj := act_injOn_roots S.factor S.deg_ge_two T
  have havoid := (S.admissible_iff_avoid T).mp hadm
  have hform := CubicKernel.formula hfac havoid
  have hcard : (rootsOf (polyTransform f T)).card = f.natDegree := by
    rw [count_roots hfac.simple, hdeg]
  -- Conjugation invariance of `u` on `rootsOf (polyTransform f T)`
  have hu_conj : ∀ z ∈ rootsOf (polyTransform f T), u (conj z) = conj (u z) := by
    intro z hz
    by_cases him : z.im = 0
    · have hzR : z = (z.re : ℂ) := Complex.ext rfl (by simp [him])
      have hni : z.re ∉ ChebUnit.I := by
        intro hxI
        have hev := (mem_aroots.mp (Multiset.mem_toFinset.mp hz)).2
        rw [hzR] at hev
        exact havoid z.re hxI hev
      have hcz : conj z = z := by rw [hzR, Complex.conj_ofReal]
      rw [hcz, hzR]
      exact Complex.ext rfl (by rw [Complex.conj_im, u_real_im_zero hni, neg_zero])
    · exact u_conj_of_im_ne_zero him
  -- Every factor `1 - u z * u w` is nonzero because `‖u z‖ < 1`
  have hfac_ne : ∀ z ∈ rootsOf (polyTransform f T), ∀ w ∈ rootsOf (polyTransform f T),
      1 - u z * u w ≠ 0 := by
    intro z hz w hw h0
    have h1 : ‖u z * u w‖ = 1 := by
      have : u z * u w = 1 := (sub_eq_zero.mp h0).symm
      rw [this, norm_one]
    rw [norm_mul] at h1
    have hlt1 := CubicKernel.off havoid hz
    have hle2 := u_le w
    nlinarith [norm_nonneg (u z), norm_nonneg (u w)]
  -- Sum of `conj` term equals sum of non-`conj` term
  have hsum_conj :
      ∑ z ∈ rootsOf (polyTransform f T), ∑ w ∈ rootsOf (polyTransform f T),
        Real.log ‖1 - conj (u z) * u w‖ =
      ∑ z ∈ rootsOf (polyTransform f T), ∑ w ∈ rootsOf (polyTransform f T),
        Real.log ‖1 - u z * u w‖ := by
    refine Finset.sum_bij (fun z _ => conj z) ?_ ?_ ?_ ?_
    · intro z hz; exact CubicSplit.conjugate hz
    · intro z1 _ z2 _ h; exact (starRingEnd ℂ).injective h
    · intro z hz; exact ⟨conj z, CubicSplit.conjugate hz, starRingEnd_self_apply z⟩
    · intro z hz
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [hu_conj z hz]
  have hsum_B :
      ∑ z ∈ rootsOf (polyTransform f T), ∑ w ∈ rootsOf (polyTransform f T),
        RadialBase.B 1 z w =
      2 * (∑ z ∈ rootsOf (polyTransform f T), ∑ w ∈ rootsOf (polyTransform f T),
          Real.log ‖1 - u z * u w‖) -
        ((f.natDegree : ℝ) ^ 2) * Real.log 4 := by
    simp only [RadialBase.B, Complex.ofReal_one, one_mul, Finset.sum_sub_distrib,
      Finset.sum_add_distrib, Finset.sum_const, hcard, nsmul_eq_mul]
    rw [hsum_conj]
    ring
  have hd_ne : (f.natDegree : ℝ) ≠ 0 := S.deg_pos_real.ne'
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow, Nat.cast_ofNat]
  have hS_eq :
      ((f.natDegree : ℝ) ^ 2 / 2) * CubicKernel.self (polyTransform f T) =
      (f.natDegree : ℝ) * ((f.natDegree : ℝ) * SweepHeight.H (polyTransform f T)) -
        ((f.natDegree ^ 2 : ℕ) : ℝ) * Real.log 2 +
        ∑ z ∈ rootsOf (polyTransform f T), ∑ w ∈ rootsOf (polyTransform f T),
          Real.log ‖1 - u z * u w‖ := by
    rw [hform, hdeg, hsum_B, hlog4]
    push_cast
    field_simp [hd_ne]
    ring
  have hprod_eq :
      ∑ z ∈ rootsOf (polyTransform f T), ∑ w ∈ rootsOf (polyTransform f T),
        Real.log ‖1 - u z * u w‖ =
      Real.log (∏ ξ ∈ rootsOf f, ∏ η ∈ rootsOf f, ‖1 - u (T.act ξ) * u (T.act η)‖) := by
    rw [Real.log_prod (fun ξ hξ => ?_)]
    · rw [hroots, Finset.sum_image hinj]
      refine Finset.sum_congr rfl fun ξ hξ => ?_
      rw [Finset.sum_image hinj, Real.log_prod]
      intro η hη
      exact (norm_pos_iff.mpr (hfac_ne (T.act ξ)
        (hroots ▸ Finset.mem_image_of_mem _ hξ) (T.act η)
        (hroots ▸ Finset.mem_image_of_mem _ hη))).ne'
    · exact (Finset.prod_pos fun η hη => norm_pos_iff.mpr (hfac_ne (T.act ξ)
        (hroots ▸ Finset.mem_image_of_mem _ hξ) (T.act η)
        (hroots ▸ Finset.mem_image_of_mem _ hη))).ne'
  have hprod_pos : 0 < ∏ ξ ∈ rootsOf f, ∏ η ∈ rootsOf f, ‖1 - u (T.act ξ) * u (T.act η)‖ :=
    Finset.prod_pos fun ξ hξ => Finset.prod_pos fun η hη =>
      norm_pos_iff.mpr (hfac_ne (T.act ξ)
        (hroots ▸ Finset.mem_image_of_mem _ hξ) (T.act η)
        (hroots ▸ Finset.mem_image_of_mem _ hη))
  unfold E_val
  rw [hS_eq, hprod_eq, Real.exp_add, Real.exp_sub,
    Real.exp_nat_mul (Real.log 2) (f.natDegree ^ 2), Real.exp_log (by norm_num : (0 : ℝ) < 2),
    Real.exp_log hprod_pos,
    Real.exp_nat_mul ((f.natDegree : ℝ) * SweepHeight.H (polyTransform f T)) f.natDegree]
  unfold Y_val
  rw [div_eq_inv_mul]

/-- Exact split of the double disk product into real diagonal, mixed blocks, and pair blocks. -/
theorem disk_prod_split {f : P} (S : OddSingleReal f) {T : Unimodular}
    (hadm : S.Admissible T) :
    (∏ ξ ∈ rootsOf f, ∏ η ∈ rootsOf f, ‖1 - u (T.act ξ) * u (T.act η)‖) =
      ‖1 - u (T.act (S.β : ℂ)) * u (T.act (S.β : ℂ))‖ *
        (∏ i : Fin S.m, ‖1 - u (T.act (S.β : ℂ)) * u (T.act (S.α i))‖ ^ 4) *
        (∏ i : Fin S.m, ∏ j : Fin S.m,
          (‖1 - u (T.act (S.α i)) * u (T.act (S.α j))‖ ^ 2 *
           ‖1 - u (T.act (S.α i)) * conj (u (T.act (S.α j)))‖ ^ 2)) := by
  set t : ℂ := u (T.act (S.β : ℂ))
  set U : Fin S.m → ℂ := fun i => u (T.act (S.α i))
  have ht_im : t.im = 0 := by
    dsimp [t]
    rw [T.act_ofReal]
    exact u_real_im_zero hadm
  have ht_conj : conj t = t := Complex.ext rfl (by rw [Complex.conj_im, ht_im, neg_zero])
  have hU_conj : ∀ i : Fin S.m, u (T.act (conj (S.α i))) = conj (U i) := fun i => by
    dsimp [U]
    rw [T.act_conj]
    exact u_conj_of_im_ne_zero (T.act_im_ne_zero
      (root_denom_ne_zero S.factor S.deg_ge_two (S.alpha_mem_roots i) T) (S.alpha_im_ne_zero i))
  have hnorm_tU : ∀ i : Fin S.m, ‖1 - t * conj (U i)‖ = ‖1 - t * U i‖ := fun i => by
    rw [← Complex.norm_conj (1 - t * U i), map_sub, map_one, map_mul, ht_conj]
  have hnorm_UU : ∀ i j : Fin S.m,
      ‖1 - conj (U i) * conj (U j)‖ = ‖1 - U i * U j‖ := fun i j => by
    rw [← Complex.norm_conj (1 - U i * U j), map_sub, map_one, map_mul]
  have hnorm_UcU : ∀ i j : Fin S.m,
      ‖1 - conj (U i) * U j‖ = ‖1 - U i * conj (U j)‖ := fun i j => by
    rw [← Complex.norm_conj (1 - U i * conj (U j)), map_sub, map_one, map_mul,
      starRingEnd_self_apply]
  rw [S.prod_rootsOf]
  simp_rw [S.prod_rootsOf]
  change (‖1 - t * t‖ * ∏ i : Fin S.m, (‖1 - t * U i‖ * ‖1 - t * u (T.act (conj (S.α i)))‖)) *
      ∏ i : Fin S.m,
        ((‖1 - U i * t‖ * ∏ j : Fin S.m, (‖1 - U i * U j‖ * ‖1 - U i * u (T.act (conj (S.α j)))‖)) *
         (‖1 - u (T.act (conj (S.α i))) * t‖ *
          ∏ j : Fin S.m, (‖1 - u (T.act (conj (S.α i))) * U j‖ *
            ‖1 - u (T.act (conj (S.α i))) * u (T.act (conj (S.α j)))‖))) = _
  simp_rw [hU_conj, hnorm_tU, hnorm_UU, hnorm_UcU]
  have hcomm : ∀ i : Fin S.m, ‖1 - U i * t‖ = ‖1 - t * U i‖ := fun i => by rw [mul_comm]
  have hcomm2 : ∀ i : Fin S.m, ‖1 - conj (U i) * t‖ = ‖1 - t * U i‖ := fun i => by
    rw [mul_comm, hnorm_tU]
  simp_rw [hcomm, hcomm2]
  have hsplit :
      (∏ i : Fin S.m,
        ((‖1 - t * U i‖ * ∏ j : Fin S.m, (‖1 - U i * U j‖ * ‖1 - U i * conj (U j)‖)) *
         (‖1 - t * U i‖ * ∏ j : Fin S.m, (‖1 - U i * conj (U j)‖ * ‖1 - U i * U j‖)))) =
      (∏ i : Fin S.m, (‖1 - t * U i‖ * ‖1 - t * U i‖)) *
      (∏ i : Fin S.m, ∏ j : Fin S.m,
        (‖1 - U i * U j‖ ^ 2 * ‖1 - U i * conj (U j)‖ ^ 2)) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    set P1 : ℝ := ∏ j : Fin S.m, (‖1 - U i * U j‖ * ‖1 - U i * conj (U j)‖)
    have hP2 : (∏ j : Fin S.m, (‖1 - U i * conj (U j)‖ * ‖1 - U i * U j‖)) = P1 :=
      Finset.prod_congr rfl fun j _ => mul_comm _ _
    have hPsq : P1 * P1 = ∏ j : Fin S.m, (‖1 - U i * U j‖ ^ 2 * ‖1 - U i * conj (U j)‖ ^ 2) := by
      dsimp [P1]
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun j _ => by ring
    rw [hP2, ← hPsq]
    ring
  rw [hsplit]
  have h4 :
      (∏ i : Fin S.m, (‖1 - t * U i‖ * ‖1 - t * U i‖)) *
      (∏ i : Fin S.m, (‖1 - t * U i‖ * ‖1 - t * U i‖)) =
      ∏ i : Fin S.m, ‖1 - t * U i‖ ^ 4 := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => by ring
  calc
    ‖1 - t * t‖ * (∏ i : Fin S.m, (‖1 - t * U i‖ * ‖1 - t * U i‖)) *
        ((∏ i : Fin S.m, (‖1 - t * U i‖ * ‖1 - t * U i‖)) *
          ∏ i : Fin S.m, ∏ j : Fin S.m, (‖1 - U i * U j‖ ^ 2 * ‖1 - U i * conj (U j)‖ ^ 2))
      = ‖1 - t * t‖ *
          ((∏ i : Fin S.m, (‖1 - t * U i‖ * ‖1 - t * U i‖)) *
            (∏ i : Fin S.m, (‖1 - t * U i‖ * ‖1 - t * U i‖))) *
          ∏ i : Fin S.m, ∏ j : Fin S.m, (‖1 - U i * U j‖ ^ 2 * ‖1 - U i * conj (U j)‖ ^ 2) := by
        ring
    _ = _ := by rw [h4]

/-- Exact quotient representation of `E(T) / (c_f * √(A * B))` as the product of the
normalized `DigitBlocks` mixed and pair ratios (each `≥ 1`). -/
theorem E_val_exact_ratio {f : P} (S : OddSingleReal f) {T : Unimodular}
    (hadm : S.Admissible T) :
    E_val f T =
      cf S * Real.sqrt (A_val S.β T * B_val S.β T) *
        (∏ i : Fin S.m,
          (‖1 - u (T.act (S.β : ℂ)) * u (T.act (S.α i))‖ ^ 4 /
            (16 * ‖u (T.act (S.β : ℂ))‖ ^ 2 * ‖u (T.act (S.α i))‖ ^ 2 *
              ‖T.act (S.β : ℂ) - T.act (S.α i)‖ ^ 2))) *
        (∏ i : Fin S.m, ∏ j : Fin S.m,
          ((‖1 - u (T.act (S.α i)) * u (T.act (S.α j))‖ ^ 2 *
            ‖1 - u (T.act (S.α i)) * conj (u (T.act (S.α j)))‖ ^ 2) /
            (16 * ‖u (T.act (S.α i))‖ ^ 2 * ‖u (T.act (S.α j))‖ ^ 2 *
              ‖T.act (S.α i) - conj (T.act (S.α j))‖ ^ 2))) := by
  have hd_eq : f.natDegree = 2 * S.m + 1 := S.deg_eq
  have hβ_den := root_denom_ne_zero S.factor S.deg_ge_two S.beta_mem_roots T
  have hα_den : ∀ i : Fin S.m, (T.c : ℂ) * S.α i + (T.h : ℂ) ≠ 0 := fun i =>
    root_denom_ne_zero S.factor S.deg_ge_two (S.alpha_mem_roots i) T
  have hMβ_pos : 0 < M_val T (S.β : ℂ) := M_val_pos T hβ_den
  have hMα_pos : ∀ i : Fin S.m, 0 < M_val T (S.α i) := fun i => M_val_pos T (hα_den i)
  -- Real diagonal via `DigitBlocks.real`
  have ht_im : (u (T.act (S.β : ℂ))).im = 0 := by
    rw [T.act_ofReal]; exact u_real_im_zero hadm
  have hdiag : ‖1 - u (T.act (S.β : ℂ)) * u (T.act (S.β : ℂ))‖ =
      4 * Real.sqrt (A_val S.β T * B_val S.β T) / M_val T (S.β : ℂ) := by
    rw [DigitBlocks.real (T.act (S.β : ℂ)) ht_im]
    have hnorm1 : ‖T.act (S.β : ℂ)‖ = A_val S.β T / ‖(T.c : ℂ) * (S.β : ℂ) + (T.h : ℂ)‖ := by
      unfold Unimodular.act A_val
      rw [norm_div]
      congr 1
      have hcast : (T.a : ℂ) * (S.β : ℂ) + (T.b : ℂ) =
          Complex.ofReal ((T.a : ℝ) * S.β + (T.b : ℝ)) := by
        rw [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_intCast, Complex.ofReal_intCast]
      rw [hcast, Complex.norm_real, Real.norm_eq_abs]
    have hnorm2 : ‖T.act (S.β : ℂ) - 1‖ =
        B_val S.β T / ‖(T.c : ℂ) * (S.β : ℂ) + (T.h : ℂ)‖ := by
      have hsub : T.act (S.β : ℂ) - 1 =
          (((T.a - T.c : ℤ) : ℂ) * (S.β : ℂ) + ((T.b - T.h : ℤ) : ℂ)) /
            ((T.c : ℂ) * (S.β : ℂ) + (T.h : ℂ)) := by
        apply mul_right_cancel₀ hβ_den
        unfold Unimodular.act
        rw [sub_mul, one_mul, div_mul_cancel₀ _ hβ_den, div_mul_cancel₀ _ hβ_den]
        push_cast
        ring
      rw [hsub, norm_div]
      unfold B_val
      congr 1
      have hcast : ((T.a - T.c : ℤ) : ℂ) * (S.β : ℂ) + ((T.b - T.h : ℤ) : ℂ) =
          Complex.ofReal (((T.a - T.c : ℤ) : ℝ) * S.β + ((T.b - T.h : ℤ) : ℝ)) := by
        rw [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_intCast, Complex.ofReal_intCast]
      rw [hcast, Complex.norm_real, Real.norm_eq_abs]
    have hC_pos : 0 < ‖(T.c : ℂ) * (S.β : ℂ) + (T.h : ℂ)‖ := norm_pos_iff.mpr hβ_den
    rw [hnorm1, hnorm2, div_mul_div_comm, ← sq,
      Real.sqrt_div (show 0 ≤ A_val S.β T * B_val S.β T from mul_nonneg (abs_nonneg _) (abs_nonneg _)),
      Real.sqrt_sq hC_pos.le]
    unfold M_val
    field_simp [hC_pos.ne', (norm_pos_iff.mpr (u_ne _)).ne']
  -- Mixed denominator identity
  have hmix_den : ∀ i : Fin S.m,
      16 * ‖u (T.act (S.β : ℂ))‖ ^ 2 * ‖u (T.act (S.α i))‖ ^ 2 *
        ‖T.act (S.β : ℂ) - T.act (S.α i)‖ ^ 2 =
      16 * ‖(S.β : ℂ) - S.α i‖ ^ 2 / (M_val T (S.β : ℂ) ^ 2 * M_val T (S.α i) ^ 2) := fun i => by
    rw [T.norm_act_sub hβ_den (hα_den i)]
    unfold M_val
    have h1 : ‖(T.c : ℂ) * (S.β : ℂ) + (T.h : ℂ)‖ ≠ 0 := norm_ne_zero_iff.mpr hβ_den
    have h2 : ‖(T.c : ℂ) * S.α i + (T.h : ℂ)‖ ≠ 0 := norm_ne_zero_iff.mpr (hα_den i)
    have h3 : ‖u (T.act (S.β : ℂ))‖ ≠ 0 := norm_ne_zero_iff.mpr (u_ne _)
    have h4 : ‖u (T.act (S.α i))‖ ≠ 0 := norm_ne_zero_iff.mpr (u_ne _)
    field_simp
  -- Pair denominator identity
  have hpair_den : ∀ i j : Fin S.m,
      16 * ‖u (T.act (S.α i))‖ ^ 2 * ‖u (T.act (S.α j))‖ ^ 2 *
        ‖T.act (S.α i) - conj (T.act (S.α j))‖ ^ 2 =
      16 * ‖S.α i - conj (S.α j)‖ ^ 2 / (M_val T (S.α i) ^ 2 * M_val T (S.α j) ^ 2) := fun i j => by
    have hcj_den := root_denom_ne_zero S.factor S.deg_ge_two (S.conj_alpha_mem_roots j) T
    rw [← T.act_conj, T.norm_act_sub (hα_den i) hcj_den, T.denom_conj_norm]
    unfold M_val
    have h1 : ‖(T.c : ℂ) * S.α i + (T.h : ℂ)‖ ≠ 0 := norm_ne_zero_iff.mpr (hα_den i)
    have h2 : ‖(T.c : ℂ) * S.α j + (T.h : ℂ)‖ ≠ 0 := norm_ne_zero_iff.mpr (hα_den j)
    have h3 : ‖u (T.act (S.α i))‖ ≠ 0 := norm_ne_zero_iff.mpr (u_ne _)
    have h4 : ‖u (T.act (S.α j))‖ ≠ 0 := norm_ne_zero_iff.mpr (u_ne _)
    field_simp
  have hmix_pos : ∀ i : Fin S.m,
      0 < 16 * ‖(S.β : ℂ) - S.α i‖ ^ 2 / (M_val T (S.β : ℂ) ^ 2 * M_val T (S.α i) ^ 2) := fun i =>
    div_pos (mul_pos (by norm_num) (pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (S.beta_ne_alpha i))) 2))
      (mul_pos (pow_pos hMβ_pos 2) (pow_pos (hMα_pos i) 2))
  have hpair_pos : ∀ i j : Fin S.m,
      0 < 16 * ‖S.α i - conj (S.α j)‖ ^ 2 / (M_val T (S.α i) ^ 2 * M_val T (S.α j) ^ 2) := fun i j =>
    div_pos (mul_pos (by norm_num) (pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (S.alpha_ne_conj_alpha i j))) 2))
      (mul_pos (pow_pos (hMα_pos i) 2) (pow_pos (hMα_pos j) 2))
  -- Power-of-2 cancellation: `2^(-d^2) * 4 * 16^m * 16^(m^2) = 2`
  have hpow2 : ((2 : ℝ) ^ (f.natDegree ^ 2))⁻¹ * 4 * (16 : ℝ) ^ S.m * ((16 : ℝ) ^ S.m) ^ S.m = 2 := by
    rw [hd_eq, show (4 : ℝ) = 2 ^ 2 by norm_num, show (16 : ℝ) = 2 ^ 4 by norm_num,
      ← pow_mul, ← pow_mul]
    have h1 : (2 : ℝ) ^ 2 * (2 : ℝ) ^ (4 * S.m) * (2 : ℝ) ^ (4 * S.m * S.m) =
        (2 : ℝ) ^ ((2 * S.m + 1) ^ 2) * 2 := by
      rw [← pow_add, ← pow_add, ← pow_succ]
      congr 1
      ring
    calc ((2 : ℝ) ^ ((2 * S.m + 1) ^ 2))⁻¹ * (2 : ℝ) ^ 2 * (2 : ℝ) ^ (4 * S.m) *
          (2 : ℝ) ^ (4 * S.m * S.m)
        = ((2 : ℝ) ^ ((2 * S.m + 1) ^ 2))⁻¹ *
            ((2 : ℝ) ^ 2 * (2 : ℝ) ^ (4 * S.m) * (2 : ℝ) ^ (4 * S.m * S.m)) := by ring
      _ = ((2 : ℝ) ^ ((2 * S.m + 1) ^ 2))⁻¹ * ((2 : ℝ) ^ ((2 * S.m + 1) ^ 2) * 2) := by rw [h1]
      _ = 2 := by rw [← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
  -- Cancel all `M_β` and `M_i` against `Y^d`
  have hM_prod_cancel :
      (Y_val f T) ^ f.natDegree * (M_val T (S.β : ℂ))⁻¹ *
        (∏ i : Fin S.m, (M_val T (S.β : ℂ) ^ 2 * M_val T (S.α i) ^ 2)⁻¹) *
        (∏ i : Fin S.m, ∏ j : Fin S.m, (M_val T (S.α i) ^ 2 * M_val T (S.α j) ^ 2)⁻¹) =
      (f.leadingCoeff : ℝ) ^ f.natDegree := by
    rw [Y_val_split S T, mul_pow, mul_pow]
    have h1 : (∏ i : Fin S.m, (M_val T (S.β : ℂ) ^ 2 * M_val T (S.α i) ^ 2)⁻¹) =
        ((M_val T (S.β : ℂ) ^ 2) ^ S.m)⁻¹ * (∏ i : Fin S.m, (M_val T (S.α i) ^ 2)⁻¹) := by
      simp_rw [mul_inv, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin, inv_pow]
    have h2 : (∏ i : Fin S.m, ∏ j : Fin S.m, (M_val T (S.α i) ^ 2 * M_val T (S.α j) ^ 2)⁻¹) =
        (∏ i : Fin S.m, ((M_val T (S.α i) ^ 2)⁻¹) ^ S.m) *
        (∏ i : Fin S.m, (M_val T (S.α i) ^ 2)⁻¹) ^ S.m := by
      simp_rw [mul_inv, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin]
    have h3 : (∏ i : Fin S.m, ((M_val T (S.α i) ^ 2)⁻¹) ^ S.m) =
        (∏ i : Fin S.m, (M_val T (S.α i) ^ 2)⁻¹) ^ S.m := by
      rw [Finset.prod_pow]
    rw [h1, h2, h3]
    set Pα : ℝ := ∏ i : Fin S.m, (M_val T (S.α i)) ^ 2
    have hPα_pos : 0 < Pα := Finset.prod_pos fun i _ => pow_pos (hMα_pos i) 2
    have hPα_inv : (∏ i : Fin S.m, (M_val T (S.α i) ^ 2)⁻¹) = Pα⁻¹ := by
      rw [Finset.prod_inv_distrib]
    rw [hPα_inv, hd_eq]
    have hβ_cancel : M_val T (S.β : ℂ) ^ (2 * S.m + 1) * (M_val T (S.β : ℂ))⁻¹ *
        ((M_val T (S.β : ℂ) ^ 2) ^ S.m)⁻¹ = 1 := by
      rw [← pow_mul, pow_succ]
      field_simp [hMβ_pos.ne']
    have hα_cancel : Pα ^ (2 * S.m + 1) * Pα⁻¹ * (Pα⁻¹) ^ S.m * (Pα⁻¹) ^ S.m = 1 := by
      rw [inv_pow, mul_assoc (Pα ^ (2 * S.m + 1) * Pα⁻¹), ← mul_inv, ← pow_add,
        show S.m + S.m = 2 * S.m by ring, pow_succ]
      field_simp [hPα_pos.ne']
    calc
      (f.leadingCoeff : ℝ) ^ (2 * S.m + 1) * M_val T (S.β : ℂ) ^ (2 * S.m + 1) *
          Pα ^ (2 * S.m + 1) * (M_val T (S.β : ℂ))⁻¹ *
          (((M_val T (S.β : ℂ) ^ 2) ^ S.m)⁻¹ * Pα⁻¹) *
          ((Pα⁻¹) ^ S.m * (Pα⁻¹) ^ S.m)
        = (f.leadingCoeff : ℝ) ^ (2 * S.m + 1) *
            (M_val T (S.β : ℂ) ^ (2 * S.m + 1) * (M_val T (S.β : ℂ))⁻¹ *
              ((M_val T (S.β : ℂ) ^ 2) ^ S.m)⁻¹) *
            (Pα ^ (2 * S.m + 1) * Pα⁻¹ * (Pα⁻¹) ^ S.m * (Pα⁻¹) ^ S.m) := by ring
      _ = (f.leadingCoeff : ℝ) ^ (2 * S.m + 1) := by rw [hβ_cancel, hα_cancel, mul_one, mul_one]
  -- Combine everything
  rw [E_val_eq_disk_prod S hadm, disk_prod_split S hadm, hdiag]
  simp_rw [hmix_den, hpair_den]
  have hmix_rew :
      (∏ i : Fin S.m, ‖1 - u (T.act (S.β : ℂ)) * u (T.act (S.α i))‖ ^ 4) =
      (16 : ℝ) ^ S.m * (∏ i : Fin S.m, ‖(S.β : ℂ) - S.α i‖ ^ 2) *
        (∏ i : Fin S.m, (M_val T (S.β : ℂ) ^ 2 * M_val T (S.α i) ^ 2)⁻¹) *
        (∏ i : Fin S.m,
          (‖1 - u (T.act (S.β : ℂ)) * u (T.act (S.α i))‖ ^ 4 /
            (16 * ‖(S.β : ℂ) - S.α i‖ ^ 2 / (M_val T (S.β : ℂ) ^ 2 * M_val T (S.α i) ^ 2)))) := by
    have h1 : (∏ i : Fin S.m,
        (16 * ‖(S.β : ℂ) - S.α i‖ ^ 2 / (M_val T (S.β : ℂ) ^ 2 * M_val T (S.α i) ^ 2))) =
        (16 : ℝ) ^ S.m * (∏ i : Fin S.m, ‖(S.β : ℂ) - S.α i‖ ^ 2) *
        (∏ i : Fin S.m, (M_val T (S.β : ℂ) ^ 2 * M_val T (S.α i) ^ 2)⁻¹) := by
      simp_rw [div_eq_mul_inv, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin]
    rw [← h1, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [mul_div_cancel₀ _ (hmix_pos i).ne']
  have hpair_rew :
      (∏ i : Fin S.m, ∏ j : Fin S.m,
        (‖1 - u (T.act (S.α i)) * u (T.act (S.α j))‖ ^ 2 *
         ‖1 - u (T.act (S.α i)) * conj (u (T.act (S.α j)))‖ ^ 2)) =
      ((16 : ℝ) ^ S.m) ^ S.m *
        (∏ i : Fin S.m, ∏ j : Fin S.m, ‖S.α i - conj (S.α j)‖ ^ 2) *
        (∏ i : Fin S.m, ∏ j : Fin S.m, (M_val T (S.α i) ^ 2 * M_val T (S.α j) ^ 2)⁻¹) *
        (∏ i : Fin S.m, ∏ j : Fin S.m,
          ((‖1 - u (T.act (S.α i)) * u (T.act (S.α j))‖ ^ 2 *
            ‖1 - u (T.act (S.α i)) * conj (u (T.act (S.α j)))‖ ^ 2) /
            (16 * ‖S.α i - conj (S.α j)‖ ^ 2 / (M_val T (S.α i) ^ 2 * M_val T (S.α j) ^ 2)))) := by
    have h1 : (∏ i : Fin S.m, ∏ j : Fin S.m,
        (16 * ‖S.α i - conj (S.α j)‖ ^ 2 / (M_val T (S.α i) ^ 2 * M_val T (S.α j) ^ 2))) =
        ((16 : ℝ) ^ S.m) ^ S.m *
        (∏ i : Fin S.m, ∏ j : Fin S.m, ‖S.α i - conj (S.α j)‖ ^ 2) *
        (∏ i : Fin S.m, ∏ j : Fin S.m, (M_val T (S.α i) ^ 2 * M_val T (S.α j) ^ 2)⁻¹) := by
      simp_rw [div_eq_mul_inv, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin]
    rw [← h1, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [mul_div_cancel₀ _ (hpair_pos i j).ne']
  rw [hmix_rew, hpair_rew]
  unfold cf
  rw [div_eq_mul_inv (4 * Real.sqrt (A_val S.β T * B_val S.β T))]
  calc
    ((2 : ℝ) ^ (f.natDegree ^ 2))⁻¹ * (Y_val f T) ^ f.natDegree *
        (4 * Real.sqrt (A_val S.β T * B_val S.β T) * (M_val T (S.β : ℂ))⁻¹ *
          ((16 : ℝ) ^ S.m * (∏ i : Fin S.m, ‖(S.β : ℂ) - S.α i‖ ^ 2) *
            (∏ i : Fin S.m, (M_val T (S.β : ℂ) ^ 2 * M_val T (S.α i) ^ 2)⁻¹) *
            (∏ i : Fin S.m,
              (‖1 - u (T.act (S.β : ℂ)) * u (T.act (S.α i))‖ ^ 4 /
                (16 * ‖(S.β : ℂ) - S.α i‖ ^ 2 / (M_val T (S.β : ℂ) ^ 2 * M_val T (S.α i) ^ 2))))) *
          (((16 : ℝ) ^ S.m) ^ S.m *
            (∏ i : Fin S.m, ∏ j : Fin S.m, ‖S.α i - conj (S.α j)‖ ^ 2) *
            (∏ i : Fin S.m, ∏ j : Fin S.m, (M_val T (S.α i) ^ 2 * M_val T (S.α j) ^ 2)⁻¹) *
            (∏ i : Fin S.m, ∏ j : Fin S.m,
              ((‖1 - u (T.act (S.α i)) * u (T.act (S.α j))‖ ^ 2 *
                ‖1 - u (T.act (S.α i)) * conj (u (T.act (S.α j)))‖ ^ 2) /
                (16 * ‖S.α i - conj (S.α j)‖ ^ 2 / (M_val T (S.α i) ^ 2 * M_val T (S.α j) ^ 2))))))
      = (((2 : ℝ) ^ (f.natDegree ^ 2))⁻¹ * 4 * (16 : ℝ) ^ S.m * ((16 : ℝ) ^ S.m) ^ S.m) *
        ((Y_val f T) ^ f.natDegree * (M_val T (S.β : ℂ))⁻¹ *
          (∏ i : Fin S.m, (M_val T (S.β : ℂ) ^ 2 * M_val T (S.α i) ^ 2)⁻¹) *
          (∏ i : Fin S.m, ∏ j : Fin S.m, (M_val T (S.α i) ^ 2 * M_val T (S.α j) ^ 2)⁻¹)) *
        (∏ i : Fin S.m, ‖(S.β : ℂ) - S.α i‖ ^ 2) *
        (∏ i : Fin S.m, ∏ j : Fin S.m, ‖S.α i - conj (S.α j)‖ ^ 2) *
        Real.sqrt (A_val S.β T * B_val S.β T) *
        (∏ i : Fin S.m,
          (‖1 - u (T.act (S.β : ℂ)) * u (T.act (S.α i))‖ ^ 4 /
            (16 * ‖(S.β : ℂ) - S.α i‖ ^ 2 / (M_val T (S.β : ℂ) ^ 2 * M_val T (S.α i) ^ 2)))) *
        (∏ i : Fin S.m, ∏ j : Fin S.m,
          ((‖1 - u (T.act (S.α i)) * u (T.act (S.α j))‖ ^ 2 *
            ‖1 - u (T.act (S.α i)) * conj (u (T.act (S.α j)))‖ ^ 2) /
            (16 * ‖S.α i - conj (S.α j)‖ ^ 2 / (M_val T (S.α i) ^ 2 * M_val T (S.α j) ^ 2)))) := by
        ring
    _ = _ := by rw [hpow2, hM_prod_cancel]

private lemma one_le_finset_prod {ι : Type*} (s : Finset ι) (g : ι → ℝ)
    (hg : ∀ i ∈ s, 1 ≤ g i) : 1 ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact one_le_mul_of_one_le_of_one_le (hg a (Finset.mem_insert_self _ _))
      (ih fun i hi => hg i (Finset.mem_insert_of_mem hi))

/-- Explicit lower bound (8) from `BoundedQuotients.md` §2:
`E(T) ≥ c_f * √(A * B)` for every admissible unimodular matrix `T`. -/
theorem E_val_lower {f : P} (S : OddSingleReal f) {T : Unimodular}
    (hadm : S.Admissible T) :
    cf S * Real.sqrt (A_val S.β T * B_val S.β T) ≤ E_val f T := by
  rw [E_val_exact_ratio S hadm]
  have ht_im : (u (T.act (S.β : ℂ))).im = 0 := by
    rw [T.act_ofReal]; exact u_real_im_zero hadm
  have hmix_ge : (1 : ℝ) ≤ ∏ i : Fin S.m,
      (‖1 - u (T.act (S.β : ℂ)) * u (T.act (S.α i))‖ ^ 4 /
        (16 * ‖u (T.act (S.β : ℂ))‖ ^ 2 * ‖u (T.act (S.α i))‖ ^ 2 *
          ‖T.act (S.β : ℂ) - T.act (S.α i)‖ ^ 2)) := by
    refine one_le_finset_prod _ _ fun i _ => ?_
    have hden_pos : 0 < 16 * ‖u (T.act (S.β : ℂ))‖ ^ 2 * ‖u (T.act (S.α i))‖ ^ 2 *
        ‖T.act (S.β : ℂ) - T.act (S.α i)‖ ^ 2 := by
      have hne : T.act (S.β : ℂ) ≠ T.act (S.α i) := fun h =>
        S.beta_ne_alpha i (act_injOn_roots S.factor S.deg_ge_two T
          S.beta_mem_roots (S.alpha_mem_roots i) h)
      have h1 : 0 < ‖u (T.act (S.β : ℂ))‖ := norm_pos_iff.mpr (u_ne _)
      have h2 : 0 < ‖u (T.act (S.α i))‖ := norm_pos_iff.mpr (u_ne _)
      have h3 : 0 < ‖T.act (S.β : ℂ) - T.act (S.α i)‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
      positivity
    rw [one_le_div hden_pos]
    exact DigitBlocks.mixed (T.act (S.β : ℂ)) (T.act (S.α i)) ht_im
  have hpair_ge : (1 : ℝ) ≤ ∏ i : Fin S.m, ∏ j : Fin S.m,
      ((‖1 - u (T.act (S.α i)) * u (T.act (S.α j))‖ ^ 2 *
        ‖1 - u (T.act (S.α i)) * conj (u (T.act (S.α j)))‖ ^ 2) /
        (16 * ‖u (T.act (S.α i))‖ ^ 2 * ‖u (T.act (S.α j))‖ ^ 2 *
          ‖T.act (S.α i) - conj (T.act (S.α j))‖ ^ 2)) := by
    refine one_le_finset_prod _ _ fun i _ => one_le_finset_prod _ _ fun j _ => ?_
    have hden_pos : 0 < 16 * ‖u (T.act (S.α i))‖ ^ 2 * ‖u (T.act (S.α j))‖ ^ 2 *
        ‖T.act (S.α i) - conj (T.act (S.α j))‖ ^ 2 := by
      have hne : T.act (S.α i) ≠ conj (T.act (S.α j)) := by
        rw [← T.act_conj]
        exact fun h => S.alpha_ne_conj_alpha i j (act_injOn_roots S.factor S.deg_ge_two T
          (S.alpha_mem_roots i) (S.conj_alpha_mem_roots j) h)
      have h1 : 0 < ‖u (T.act (S.α i))‖ := norm_pos_iff.mpr (u_ne _)
      have h2 : 0 < ‖u (T.act (S.α j))‖ := norm_pos_iff.mpr (u_ne _)
      have h3 : 0 < ‖T.act (S.α i) - conj (T.act (S.α j))‖ :=
        norm_pos_iff.mpr (sub_ne_zero.mpr hne)
      positivity
    rw [one_le_div hden_pos]
    exact DigitBlocks.pair (T.act (S.α i)) (T.act (S.α j))
  have hbase_nn : 0 ≤ cf S * Real.sqrt (A_val S.β T * B_val S.β T) :=
    mul_nonneg (cf_pos S).le (Real.sqrt_nonneg _)
  have hprod_ge : (1 : ℝ) ≤
      (∏ i : Fin S.m,
        (‖1 - u (T.act (S.β : ℂ)) * u (T.act (S.α i))‖ ^ 4 /
          (16 * ‖u (T.act (S.β : ℂ))‖ ^ 2 * ‖u (T.act (S.α i))‖ ^ 2 *
            ‖T.act (S.β : ℂ) - T.act (S.α i)‖ ^ 2))) *
      (∏ i : Fin S.m, ∏ j : Fin S.m,
        ((‖1 - u (T.act (S.α i)) * u (T.act (S.α j))‖ ^ 2 *
          ‖1 - u (T.act (S.α i)) * conj (u (T.act (S.α j)))‖ ^ 2) /
          (16 * ‖u (T.act (S.α i))‖ ^ 2 * ‖u (T.act (S.α j))‖ ^ 2 *
            ‖T.act (S.α i) - conj (T.act (S.α j))‖ ^ 2))) :=
    one_le_mul_of_one_le_of_one_le hmix_ge hpair_ge
  rw [mul_assoc]
  exact le_mul_of_one_le_right hbase_nn hprod_ge

/-! ### Explicit `Y(T)` bounds (7) -/

/-- Explicit lower constant for `Y(T) ≥ cY_lo * N^(d-1) * (A + B)`. -/
def cY_lo {f : P} (S : OddSingleReal f) : ℝ :=
  (f.leadingCoeff : ℝ) * ∏ i : Fin S.m, (1 / (1 + (‖S.α i‖ + 1) / |(S.α i).im|)) ^ 2

/-- Explicit upper constant for `Y(T) ≤ cY_hi * N^(d-1) * (A + B)`. -/
def cY_hi {f : P} (S : OddSingleReal f) : ℝ :=
  2 * (f.leadingCoeff : ℝ) * ∏ i : Fin S.m, (6 * (‖S.α i‖ + 1)) ^ 2

lemma cY_lo_pos {f : P} (S : OddSingleReal f) : 0 < cY_lo S := by
  unfold cY_lo
  have ha : (0 : ℝ) < (f.leadingCoeff : ℝ) := by exact_mod_cast S.factor.lead
  have hp : 0 < ∏ i : Fin S.m, (1 / (1 + (‖S.α i‖ + 1) / |(S.α i).im|)) ^ 2 :=
    Finset.prod_pos fun i _ => by
      have him : 0 < |(S.α i).im| := abs_pos.mpr (S.alpha_im_ne_zero i)
      positivity
  positivity

lemma cY_hi_pos {f : P} (S : OddSingleReal f) : 0 < cY_hi S := by
  unfold cY_hi
  have ha : (0 : ℝ) < (f.leadingCoeff : ℝ) := by exact_mod_cast S.factor.lead
  have hp : 0 < ∏ i : Fin S.m, (6 * (‖S.α i‖ + 1)) ^ 2 :=
    Finset.prod_pos fun i _ => by positivity
  positivity

/-- Two-sided height comparison (7a): `Y ≍_f N^(d - 1) * (A + B)`. -/
theorem Y_val_equiv {f : P} (S : OddSingleReal f) {T : Unimodular}
    (hadm : S.Admissible T) :
    cY_lo S * T.N ^ (f.natDegree - 1) * (A_val S.β T + B_val S.β T) ≤ Y_val f T ∧
    Y_val f T ≤ cY_hi S * T.N ^ (f.natDegree - 1) * (A_val S.β T + B_val S.β T) := by
  have hdenR : (T.c : ℝ) * S.β + (T.h : ℝ) ≠ 0 := by
    intro h0
    apply root_denom_ne_zero S.factor S.deg_ge_two S.beta_mem_roots T
    have hcast : (T.c : ℂ) * (S.β : ℂ) + (T.h : ℂ) =
        Complex.ofReal ((T.c : ℝ) * S.β + (T.h : ℝ)) := by
      rw [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_intCast, Complex.ofReal_intCast]
    rw [hcast, h0, Complex.ofReal_zero]
  have hMβ := M_val_beta_eq T hdenR hadm
  have hA_nn : 0 ≤ A_val S.β T := abs_nonneg _
  have hB_nn : 0 ≤ B_val S.β T := abs_nonneg _
  have hMβ_lo : A_val S.β T + B_val S.β T ≤ M_val T (S.β : ℂ) := by
    rw [hMβ]
    have h1 := Real.sq_sqrt hA_nn
    have h2 := Real.sq_sqrt hB_nn
    have h3 : 0 ≤ Real.sqrt (A_val S.β T) * Real.sqrt (B_val S.β T) := by positivity
    nlinarith
  have hMβ_hi : M_val T (S.β : ℂ) ≤ 2 * (A_val S.β T + B_val S.β T) := by
    rw [hMβ]
    have h1 := Real.sq_sqrt hA_nn
    have h2 := Real.sq_sqrt hB_nn
    have h3 : 0 ≤ (Real.sqrt (A_val S.β T) - Real.sqrt (B_val S.β T)) ^ 2 := sq_nonneg _
    nlinarith
  have hd1 : f.natDegree - 1 = 2 * S.m := by have := S.deg_eq; omega
  have hN_pos : 0 < T.N := T.N_pos
  have ha0 : (0 : ℝ) < (f.leadingCoeff : ℝ) := by exact_mod_cast S.factor.lead
  have hprod_lo :
      (∏ i : Fin S.m, (1 / (1 + (‖S.α i‖ + 1) / |(S.α i).im|)) ^ 2) * T.N ^ (2 * S.m) ≤
      ∏ i : Fin S.m, (M_val T (S.α i)) ^ 2 := by
    have hNpow : T.N ^ (2 * S.m) = ∏ _i : Fin S.m, T.N ^ 2 := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul, mul_comm]
    rw [hNpow, ← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod (fun i _ => by positivity) fun i _ => ?_
    rw [← mul_pow]
    have hb := (M_val_nonreal_bounds (S.alpha_im_ne_zero i) T).1
    have hnn : 0 ≤ (1 / (1 + (‖S.α i‖ + 1) / |(S.α i).im|)) * T.N := by
      have him : 0 < |(S.α i).im| := abs_pos.mpr (S.alpha_im_ne_zero i)
      positivity
    exact pow_le_pow_left₀ hnn hb 2
  have hprod_hi :
      (∏ i : Fin S.m, (M_val T (S.α i)) ^ 2) ≤
      (∏ i : Fin S.m, (6 * (‖S.α i‖ + 1)) ^ 2) * T.N ^ (2 * S.m) := by
    have hNpow : T.N ^ (2 * S.m) = ∏ _i : Fin S.m, T.N ^ 2 := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul, mul_comm]
    rw [hNpow, ← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod (fun i _ => sq_nonneg _) fun i _ => ?_
    rw [← mul_pow]
    have hb := (M_val_nonreal_bounds (S.alpha_im_ne_zero i) T).2
    have hM_nn : 0 ≤ M_val T (S.α i) :=
      (M_val_pos T (root_denom_ne_zero S.factor S.deg_ge_two (S.alpha_mem_roots i) T)).le
    exact pow_le_pow_left₀ hM_nn hb 2
  rw [Y_val_split S T, hd1]
  unfold cY_lo cY_hi
  constructor
  · have h1 := mul_le_mul hMβ_lo hprod_lo (by positivity) (by linarith)
    have h2 := mul_le_mul_of_nonneg_left h1 ha0.le
    linarith
  · have h1 := mul_le_mul hMβ_hi hprod_hi (Finset.prod_nonneg fun i _ => sq_nonneg _) (by linarith)
    have h2 := mul_le_mul_of_nonneg_left h1 ha0.le
    linarith

/-- Lower bounds (7b): `Y ≫_f N^(d - 1) / Q`, `Y ≫_f N^(d - 2)`, and `Y ≫_f Q^(d - 2)`. -/
theorem Y_val_lower_Q_N {f : P} (S : OddSingleReal f) {T : Unimodular}
    (hadm : S.Admissible T) :
    cY_lo S * T.N ^ (f.natDegree - 1) / T.Q ≤ Y_val f T ∧
    (cY_lo S / 2) * T.N ^ (f.natDegree - 2) ≤ Y_val f T ∧
    (cY_lo S / (2 : ℝ) ^ (f.natDegree - 1)) * T.Q ^ (f.natDegree - 2) ≤ Y_val f T := by
  have hY := (Y_val_equiv S hadm).1
  have hdet := one_le_Q_mul_A_add_B S.β T
  have hQ_pos := T.Q_pos
  have hN_pos := T.N_pos
  have hAB : 1 / T.Q ≤ A_val S.β T + B_val S.β T := (div_le_iff₀ hQ_pos).mpr (by linarith)
  have h1 : cY_lo S * T.N ^ (f.natDegree - 1) / T.Q ≤ Y_val f T := by
    have hm := mul_le_mul_of_nonneg_left hAB
      (mul_nonneg (cY_lo_pos S).le (pow_nonneg hN_pos.le (f.natDegree - 1)))
    rw [mul_one_div] at hm
    exact hm.trans hY
  have hd_split : f.natDegree - 1 = (f.natDegree - 2) + 1 := by
    have := S.deg_ge_three; omega
  have h2 : (cY_lo S / 2) * T.N ^ (f.natDegree - 2) ≤ Y_val f T := by
    refine le_trans ?_ h1
    rw [hd_split, pow_succ]
    have hQ2N : T.Q ≤ 2 * T.N := T.Q_le_two_N
    have hle : T.N / (2 * T.N) ≤ T.N / T.Q :=
      div_le_div_of_nonneg_left hN_pos.le hQ_pos hQ2N
    have hhalf : T.N / (2 * T.N) = 1 / 2 := by field_simp
    rw [hhalf] at hle
    have hfac : 0 ≤ cY_lo S * T.N ^ (f.natDegree - 2) :=
      mul_nonneg (cY_lo_pos S).le (pow_nonneg hN_pos.le _)
    have hm := mul_le_mul_of_nonneg_left hle hfac
    calc (cY_lo S / 2) * T.N ^ (f.natDegree - 2)
        = (cY_lo S * T.N ^ (f.natDegree - 2)) * (1 / 2) := by ring
      _ ≤ (cY_lo S * T.N ^ (f.natDegree - 2)) * (T.N / T.Q) := hm
      _ = cY_lo S * (T.N ^ (f.natDegree - 2) * T.N) / T.Q := by ring
  have h3 : (cY_lo S / (2 : ℝ) ^ (f.natDegree - 1)) * T.Q ^ (f.natDegree - 2) ≤ Y_val f T := by
    refine le_trans ?_ h1
    have hQ2 : T.Q / 2 ≤ T.N := by linarith [T.Q_le_two_N]
    have hpow : (T.Q / 2) ^ (f.natDegree - 1) ≤ T.N ^ (f.natDegree - 1) :=
      pow_le_pow_left₀ (by positivity) hQ2 _
    rw [div_pow] at hpow
    have hpow' : cY_lo S * (T.Q ^ (f.natDegree - 1) / (2 : ℝ) ^ (f.natDegree - 1)) / T.Q ≤
        cY_lo S * T.N ^ (f.natDegree - 1) / T.Q := by
      gcongr
      exact (cY_lo_pos S).le
    refine le_trans ?_ hpow'
    rw [hd_split, pow_succ]
    have h2pos : (2 : ℝ) ^ (f.natDegree - 2 + 1) ≠ 0 := by positivity
    field_simp [hQ_pos.ne', h2pos]
    exact le_of_eq (by ring)
  exact ⟨h1, h2, h3⟩

#print axioms rawTransform_map_eq
#print axioms rawTransform_irred
#print axioms polyTransform_factor
#print axioms M_val_eq_L_add_sqrt
#print axioms M_val_beta_eq
#print axioms one_le_Q_mul_A_add_B
#print axioms M_val_nonreal_bounds
#print axioms Y_val_eq_prod
#print axioms E_val_eq_disk_prod
#print axioms E_val_exact_ratio
#print axioms E_val_lower
#print axioms Y_val_equiv
#print axioms Y_val_lower_Q_N

end NeonDigitLower
