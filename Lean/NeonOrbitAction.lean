import CubicKernel
import CubicDisk
import CubicSplit
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.FieldTheory.SplittingField.Construction

/-!
Exact finite disk product formula for `CubicKernel.self`, together with the
`GL₂(ℤ)` unimodular orbit action on primitive irreducible integral polynomials
of degree at least two.

Main exports:
- `NeonOrbitAction.disk_product`: exact finite disk product formula (4)/(3).
- `NeonOrbitAction.Unimodular`, `NeonOrbitAction.invMat`, `NeonOrbitAction.homogEval`,
  `NeonOrbitAction.mobius`, `NeonOrbitAction.mobiusR`, `NeonOrbitAction.orbitPoly`,
  `NeonOrbitAction.Admissible`.
- Preservation of degree, positive leading coefficient, primitivity, irreducibility,
  `Factor`, complex root set under `mobius M`, exact discriminant, splitting field
  (both as an `IntermediateField ℚ ℂ` and via `SplittingField` `AlgEquiv`), and
  real root count.
- Exact admissibility equivalence on `ChebUnit.I`.
-/

noncomputable section
open Real Polynomial TraceRoots TraceNormalize ChebUnit SweepBase SweepHeight
open scoped Classical ComplexConjugate Matrix

namespace NeonOrbitAction

/-! ### Exact finite disk product formula -/

lemma conj_u {z : ℂ} (hu : ‖u z‖ < 1) : u (conj z) = conj (u z) := by
  have hn : conj (u z) ≠ 0 := by
    rw [← norm_ne_zero_iff, Complex.norm_conj]
    exact norm_ne_zero_iff.mpr (u_ne z)
  apply CubicDisk.unique hn (by rwa [Complex.norm_conj])
  simpa [ChebBernstein.J, map_ofNat] using congrArg (conj : ℂ → ℂ) (J_u z)

lemma exp_mul_H {p : P} (hp : Factor p) :
    exp ((p.natDegree : ℝ) * H p) = (p.leadingCoeff : ℝ) / ∏ z ∈ rootsOf p, ‖u z‖ := by
  have hd : (p.natDegree : ℝ) ≠ 0 := (ChebOrbit.pos hp).ne'
  have hlc : 0 < (p.leadingCoeff : ℝ) := by exact_mod_cast hp.lead
  have hlog : logLead p = log (p.leadingCoeff : ℝ) := by
    rw [logLead, Complex.norm_intCast, abs_of_pos hlc]
  have hprod_pos : 0 < ∏ z ∈ rootsOf p, ‖u z‖ :=
    Finset.prod_pos fun z _ => norm_pos_iff.mpr (u_ne z)
  rw [H, mul_div_cancel₀ _ hd, hlog, exp_add, exp_log hlc]
  have hG : ∑ z ∈ rootsOf p, G z = -log (∏ z ∈ rootsOf p, ‖u z‖) := by
    rw [log_prod fun z _ => norm_ne_zero_iff.mpr (u_ne z), ← Finset.sum_neg_distrib]
    rfl
  rw [hG, exp_neg, exp_log hprod_pos, div_eq_mul_inv]

lemma disk_product_log {p : P} (hp : Factor p) (hn : ∀ x ∈ I, aeval (x:ℂ) p ≠ 0) :
    CubicKernel.self p = 2 * H p - log 4 +
      (2 / (p.natDegree : ℝ) ^ 2) *
        ∑ z ∈ rootsOf p, ∑ w ∈ rootsOf p, log ‖1 - u z * u w‖ := by
  have hd : (p.natDegree : ℝ) ≠ 0 := (ChebOrbit.pos hp).ne'
  have hcard : ((rootsOf p).card : ℝ) = p.natDegree := by exact_mod_cast count_roots hp.simple
  have hconj_sum :
      ∑ z ∈ rootsOf p, ∑ w ∈ rootsOf p, log ‖1 - conj (u z) * u w‖ =
        ∑ z ∈ rootsOf p, ∑ w ∈ rootsOf p, log ‖1 - u z * u w‖ := by
    have h1 :
        ∑ z ∈ rootsOf p, ∑ w ∈ rootsOf p, log ‖1 - conj (u z) * u w‖ =
          ∑ z ∈ rootsOf p, ∑ w ∈ rootsOf p, log ‖1 - u (conj z) * u w‖ := by
      refine Finset.sum_congr rfl fun z hz => Finset.sum_congr rfl fun w _ => ?_
      rw [conj_u (CubicKernel.off hn hz)]
    rw [h1]
    refine Finset.sum_bij (fun z _ => conj z) (fun z hz => CubicSplit.conjugate hz)
      (fun z₁ _ z₂ _ h => (starRingEnd ℂ).injective h)
      (fun z hz => ⟨conj z, CubicSplit.conjugate hz, starRingEnd_self_apply z⟩)
      (fun _ _ => rfl)
  have hB :
      ∑ z ∈ rootsOf p, ∑ w ∈ rootsOf p, RadialBase.B 1 z w =
        2 * (∑ z ∈ rootsOf p, ∑ w ∈ rootsOf p, log ‖1 - u z * u w‖) -
          (p.natDegree : ℝ) ^ 2 * log 4 := by
    have hexp :
        ∀ z ∈ rootsOf p, ∑ w ∈ rootsOf p, RadialBase.B 1 z w =
          (∑ w ∈ rootsOf p, log ‖1 - conj (u z) * u w‖) +
            (∑ w ∈ rootsOf p, log ‖1 - u z * u w‖) - (p.natDegree : ℝ) * log 4 := by
      intro z _
      simp only [RadialBase.B, Complex.ofReal_one, one_mul, Finset.sum_sub_distrib,
        Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hcard]
    rw [Finset.sum_congr rfl hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      Finset.sum_const, nsmul_eq_mul, hcard, hconj_sum]
    ring
  rw [CubicKernel.formula hp hn, hB]
  field_simp [hd]
  ring

theorem disk_product {p : P} (hp : Factor p) (hn : ∀ x ∈ I, aeval (x:ℂ) p ≠ 0) :
    exp ((p.natDegree : ℝ) ^ 2 * CubicKernel.self p / 2) =
      (exp ((p.natDegree : ℝ) * H p) / (2 : ℝ) ^ p.natDegree) ^ p.natDegree *
        ∏ z ∈ rootsOf p, ∏ w ∈ rootsOf p, ‖1 - u z * u w‖ := by
  have hd : (p.natDegree : ℝ) ≠ 0 := (ChebOrbit.pos hp).ne'
  have hlog4 : log (4 : ℝ) = 2 * log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow, Nat.cast_ofNat]
  have hpos : ∀ z ∈ rootsOf p, ∀ w ∈ rootsOf p, 0 < ‖1 - u z * u w‖ := by
    intro z hz w hw
    apply norm_pos_iff.mpr
    refine sub_ne_zero.mpr fun h => ?_
    have hlt : ‖u z * u w‖ < 1 := by
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (u_le z)).trans_lt (CubicKernel.off hn hw)
    rw [← h, norm_one] at hlt
    exact lt_irrefl _ hlt
  have hprod :
      exp (∑ z ∈ rootsOf p, ∑ w ∈ rootsOf p, log ‖1 - u z * u w‖) =
        ∏ z ∈ rootsOf p, ∏ w ∈ rootsOf p, ‖1 - u z * u w‖ := by
    rw [exp_sum]
    refine Finset.prod_congr rfl fun z hz => ?_
    rw [exp_sum]
    refine Finset.prod_congr rfl fun w hw => exp_log (hpos z hz w hw)
  have hpow :
      (exp ((p.natDegree : ℝ) * H p) / (2 : ℝ) ^ p.natDegree) ^ p.natDegree =
        exp ((p.natDegree : ℝ) ^ 2 * H p - (p.natDegree : ℝ) ^ 2 * log 2) := by
    have h2 : (2 : ℝ) ^ p.natDegree = exp ((p.natDegree : ℝ) * log 2) := by
      rw [exp_nat_mul, exp_log (by norm_num)]
    rw [h2, ← exp_sub, ← exp_nat_mul]
    congr 1
    ring
  rw [disk_product_log hp hn, hlog4, hpow, ← hprod, ← exp_add]
  congr 1
  field_simp [hd]

/-! ### Unimodular matrices and homogenization -/

def Unimodular (M : Matrix (Fin 2) (Fin 2) ℤ) : Prop := |M.det| = 1

def invMat (M : Matrix (Fin 2) (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ :=
  M.det • !![M 1 1, -M 0 1; -M 1 0, M 0 0]

lemma Unimodular.det_eq_one_or_neg_one {M : Matrix (Fin 2) (Fin 2) ℤ} (hM : Unimodular M) :
    M.det = 1 ∨ M.det = -1 := abs_eq (by decide : (0 : ℤ) ≤ 1) |>.mp hM

lemma Unimodular.det_sq {M : Matrix (Fin 2) (Fin 2) ℤ} (hM : Unimodular M) :
    M.det ^ 2 = 1 := by
  rcases hM.det_eq_one_or_neg_one with h | h <;> simp [h]

lemma Unimodular.det_ne_zero {M : Matrix (Fin 2) (Fin 2) ℤ} (hM : Unimodular M) :
    M.det ≠ 0 := by
  rcases hM.det_eq_one_or_neg_one with h | h <;> simp [h]

lemma Unimodular.det_abs_real {M : Matrix (Fin 2) (Fin 2) ℤ} (hM : Unimodular M) :
    |(M.det : ℝ)| = 1 := by
  exact_mod_cast hM

lemma Unimodular.det_norm_complex {M : Matrix (Fin 2) (Fin 2) ℤ} (hM : Unimodular M) :
    ‖(M.det : ℂ)‖ = 1 := by
  rw [Complex.norm_intCast, hM.det_abs_real]

lemma Unimodular.one : Unimodular (1 : Matrix (Fin 2) (Fin 2) ℤ) := by
  simp [Unimodular]

lemma Unimodular.mul {M N : Matrix (Fin 2) (Fin 2) ℤ}
    (hM : Unimodular M) (hN : Unimodular N) : Unimodular (M * N) := by
  rw [Unimodular, Matrix.det_mul, abs_mul, hM, hN, one_mul]

lemma Unimodular.ofGL (M : GL (Fin 2) ℤ) : Unimodular (M : Matrix (Fin 2) (Fin 2) ℤ) := by
  have hu : IsUnit (M : Matrix (Fin 2) (Fin 2) ℤ).det := by
    have h := congrArg Matrix.det M.mul_inv
    rw [Matrix.det_mul, Matrix.det_one] at h
    exact isUnit_iff_exists_inv.mpr ⟨_, h⟩
  rcases Int.isUnit_iff.mp hu with h | h <;> simp [Unimodular, h]

lemma det_fin_two (M : Matrix (Fin 2) (Fin 2) ℤ) :
    M.det = M 0 0 * M 1 1 - M 0 1 * M 1 0 := Matrix.det_fin_two M

lemma Unimodular.mul_invMat {M : Matrix (Fin 2) (Fin 2) ℤ} (hM : Unimodular M) :
    M * invMat M = 1 := by
  have hdet := det_fin_two M
  rcases hM.det_eq_one_or_neg_one with h | h <;>
    (rw [h] at hdet; ext i j; fin_cases i <;> fin_cases j <;>
      simp [invMat, Matrix.mul_apply, Fin.sum_univ_two, h] <;> linarith)

lemma Unimodular.invMat_mul {M : Matrix (Fin 2) (Fin 2) ℤ} (hM : Unimodular M) :
    invMat M * M = 1 := by
  have hdet := det_fin_two M
  rcases hM.det_eq_one_or_neg_one with h | h <;>
    (rw [h] at hdet; ext i j; fin_cases i <;> fin_cases j <;>
      simp [invMat, Matrix.mul_apply, Fin.sum_univ_two, h] <;> linarith)

lemma Unimodular.inv {M : Matrix (Fin 2) (Fin 2) ℤ} (hM : Unimodular M) :
    Unimodular (invMat M) := by
  have h := congrArg Matrix.det hM.mul_invMat
  rw [Matrix.det_mul, Matrix.det_one] at h
  have ha := congrArg abs h
  rw [abs_mul, hM, one_mul, abs_one] at ha
  exact ha

lemma Unimodular.row1_ne_zero {M : Matrix (Fin 2) (Fin 2) ℤ} (hM : Unimodular M) :
    M 1 0 ≠ 0 ∨ M 1 1 ≠ 0 := by
  by_contra h
  push Not at h
  have hd := hM.det_ne_zero
  rw [det_fin_two, h.1, h.2] at hd
  simp at hd

lemma Unimodular.col0_ne_zero {M : Matrix (Fin 2) (Fin 2) ℤ} (hM : Unimodular M) :
    M 0 0 ≠ 0 ∨ M 1 0 ≠ 0 := by
  by_contra h
  push Not at h
  have hd := hM.det_ne_zero
  rw [det_fin_two, h.1, h.2] at hd
  simp at hd

lemma Unimodular.norm_row1_pos {M : Matrix (Fin 2) (Fin 2) ℤ} (hM : Unimodular M) :
    0 < Real.sqrt ((M 1 0 : ℝ) ^ 2 + (M 1 1 : ℝ) ^ 2) := by
  apply Real.sqrt_pos.mpr
  rcases hM.row1_ne_zero with h | h
  · have h' : (M 1 0 : ℝ) ≠ 0 := by exact_mod_cast h
    positivity
  · have h' : (M 1 1 : ℝ) ≠ 0 := by exact_mod_cast h
    positivity

/-- Homogenized binary form of `f : ℤ[X]` evaluated at `(x, y)` in any commutative ring `R`. -/
def homogEval {R : Type*} [CommRing R] (f : P) (x y : R) : R :=
  ∑ i ∈ Finset.range (f.natDegree + 1), (f.coeff i : R) * x ^ i * y ^ (f.natDegree - i)

lemma homogEval_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (f : P) (x y : R) :
    φ (homogEval f x y) = homogEval f (φ x) (φ y) := by
  simp only [homogEval, map_sum, map_mul, map_pow, map_intCast]

lemma homogEval_one {R : Type*} [CommRing R] (f : P) (x : R) :
    homogEval f x 1 = aeval x f := by
  rw [homogEval, aeval_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [zsmul_eq_mul]

lemma homogEval_zero_right {R : Type*} [CommRing R] (f : P) (x : R) :
    homogEval f x 0 = (f.leadingCoeff : R) * x ^ f.natDegree := by
  rw [homogEval, Finset.sum_range_succ, Finset.sum_eq_zero, zero_add, Nat.sub_self, pow_zero,
    mul_one, leadingCoeff]
  intro i hi
  have hlt : 0 < f.natDegree - i := Nat.sub_pos_of_lt (Finset.mem_range.mp hi)
  rw [zero_pow hlt.ne', mul_zero]

lemma homogEval_scale {R : Type*} [CommRing R] (f : P) (c x y : R) :
    homogEval f (c * x) (c * y) = c ^ f.natDegree * homogEval f x y := by
  rw [homogEval, homogEval, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hle : i ≤ f.natDegree := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  rw [mul_pow, mul_pow]
  have hpow : c ^ i * c ^ (f.natDegree - i) = c ^ f.natDegree := by
    rw [← pow_add, Nat.add_sub_cancel' hle]
  calc
    (f.coeff i : R) * (c ^ i * x ^ i) * (c ^ (f.natDegree - i) * y ^ (f.natDegree - i))
        = (c ^ i * c ^ (f.natDegree - i)) * ((f.coeff i : R) * x ^ i * y ^ (f.natDegree - i)) := by
            ring
    _ = c ^ f.natDegree * ((f.coeff i : R) * x ^ i * y ^ (f.natDegree - i)) := by rw [hpow]

lemma homogEval_div {K : Type*} [Field K] (f : P) (x : K) {y : K} (hy : y ≠ 0) :
    homogEval f x y = y ^ f.natDegree * aeval (x / y) f := by
  rw [← homogEval_one, ← homogEval_scale, mul_div_cancel₀ x hy, mul_one]

lemma homogEval_natDegree_zero {R : Type*} [CommRing R] {f : P} (h : f.natDegree = 0) (x y : R) :
    homogEval f x y = (f.coeff 0 : R) := by
  simp [homogEval, h]

lemma homogEval_neg {R : Type*} [CommRing R] (f : P) (x y : R) :
    homogEval (-f) x y = -homogEval f x y := by
  simp only [homogEval, natDegree_neg, coeff_neg, Int.cast_neg, neg_mul, Finset.sum_neg_distrib]

lemma homogEval_complex_multiset (f : P) (u v : ℂ) :
    homogEval f u v =
      (f.leadingCoeff : ℂ) * ((f.aroots ℂ).map fun t => u - v * t).prod := by
  have hcard : (f.aroots ℂ).card = f.natDegree := by
    rw [aroots_def, ← (IsAlgClosed.splits _).natDegree_eq_card_roots,
      natDegree_map_eq_of_injective (FaithfulSMul.algebraMap_injective ℤ ℂ)]
  by_cases hv : v = 0
  · subst hv
    rw [homogEval_zero_right]
    simp [hcard]
  · rw [homogEval_div f u hv, fact_eval f (u / v)]
    have hmul :
        v ^ (f.aroots ℂ).card * ((f.aroots ℂ).map fun t => u / v - t).prod =
          ((f.aroots ℂ).map fun t => u - v * t).prod := by
      have h1 :
          v ^ (f.aroots ℂ).card * ((f.aroots ℂ).map fun t => u / v - t).prod =
            ((f.aroots ℂ).map fun t => v * (u / v - t)).prod := by
        induction f.aroots ℂ using Multiset.induction_on with
        | empty => simp
        | cons a s ih =>
          simp only [Multiset.card_cons, Multiset.map_cons, Multiset.prod_cons, pow_succ]
          calc
            v ^ s.card * v * ((u / v - a) * (Multiset.map (fun t => u / v - t) s).prod)
                = v * (u / v - a) * (v ^ s.card * (Multiset.map (fun t => u / v - t) s).prod) := by
                    ring
            _ = v * (u / v - a) * (Multiset.map (fun t => v * (u / v - t)) s).prod := by rw [ih]
      rw [h1]
      congr 1
      refine Multiset.map_congr rfl fun t _ => ?_
      field_simp [hv]
    rw [← hcard]
    calc
      v ^ (f.aroots ℂ).card *
          ((f.leadingCoeff : ℂ) * ((f.aroots ℂ).map fun t => u / v - t).prod)
          = (f.leadingCoeff : ℂ) *
              (v ^ (f.aroots ℂ).card * ((f.aroots ℂ).map fun t => u / v - t).prod) := by ring
      _ = (f.leadingCoeff : ℂ) * ((f.aroots ℂ).map fun t => u - v * t).prod := by rw [hmul]

lemma homogEval_complex_prod {f : P} (hn : (f.aroots ℂ).Nodup) (u v : ℂ) :
    homogEval f u v = (f.leadingCoeff : ℂ) * ∏ t ∈ rootsOf f, (u - v * t) := by
  rw [homogEval_complex_multiset f]
  congr 1
  change ((f.aroots ℂ).map fun t => u - v * t).prod =
    (((f.aroots ℂ).toFinset.val).map fun t => u - v * t).prod
  rw [Multiset.toFinset_val, Multiset.dedup_eq_self.mpr hn]

/-! ### Möbius transformations -/

def mobius (M : Matrix (Fin 2) (Fin 2) ℤ) (t : ℂ) : ℂ :=
  ((M 0 0 : ℂ) * t + (M 0 1 : ℂ)) / ((M 1 0 : ℂ) * t + (M 1 1 : ℂ))

def mobiusR (M : Matrix (Fin 2) (Fin 2) ℤ) (t : ℝ) : ℝ :=
  ((M 0 0 : ℝ) * t + (M 0 1 : ℝ)) / ((M 1 0 : ℝ) * t + (M 1 1 : ℝ))

lemma mobius_ofReal (M : Matrix (Fin 2) (Fin 2) ℤ) (t : ℝ) :
    mobius M (t : ℂ) = (mobiusR M t : ℂ) := by
  simp [mobius, mobiusR]

lemma mobius_conj (M : Matrix (Fin 2) (Fin 2) ℤ) (z : ℂ) :
    mobius M (conj z) = conj (mobius M z) := by
  simp [mobius]

lemma mobius_sub (M : Matrix (Fin 2) (Fin 2) ℤ) {z w : ℂ}
    (hz : (M 1 0 : ℂ) * z + (M 1 1 : ℂ) ≠ 0)
    (hw : (M 1 0 : ℂ) * w + (M 1 1 : ℂ) ≠ 0) :
    mobius M z - mobius M w =
      (M.det : ℂ) * (z - w) /
        (((M 1 0 : ℂ) * z + (M 1 1 : ℂ)) * ((M 1 0 : ℂ) * w + (M 1 1 : ℂ))) := by
  unfold mobius
  rw [div_sub_div _ _ hz hw, det_fin_two]
  push_cast
  ring

lemma mobius_im (M : Matrix (Fin 2) (Fin 2) ℤ) {z : ℂ}
    (hz : (M 1 0 : ℂ) * z + (M 1 1 : ℂ) ≠ 0) :
    (mobius M z).im = (M.det : ℝ) * z.im / ‖(M 1 0 : ℂ) * z + (M 1 1 : ℂ)‖ ^ 2 := by
  let d : ℂ := (M 1 0 : ℂ) * z + (M 1 1 : ℂ)
  have hd : d ≠ 0 := hz
  have hconj_ne : conj d ≠ 0 := (map_ne_zero_iff (starRingEnd ℂ) (starRingEnd ℂ).injective).mpr hd
  have hmul : d * conj d = ((‖d‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have h1 : mobius M z = ((M 0 0 : ℂ) * z + (M 0 1 : ℂ)) * conj d / ((‖d‖ ^ 2 : ℝ) : ℂ) := by
    unfold mobius
    change ((M 0 0 : ℂ) * z + (M 0 1 : ℂ)) / d = _
    rw [← hmul, mul_div_mul_right _ _ hconj_ne]
  rw [h1, Complex.div_ofReal_im]
  congr 1
  change (((M 0 0 : ℂ) * z + (M 0 1 : ℂ)) * conj ((M 1 0 : ℂ) * z + (M 1 1 : ℂ))).im = _
  simp only [map_add, map_mul, map_intCast, Complex.mul_im, Complex.add_re,
    Complex.add_im, Complex.mul_re, Complex.intCast_re, Complex.intCast_im, Complex.conj_re,
    Complex.conj_im, det_fin_two]
  push_cast
  ring

lemma mobius_im_eq_zero_iff {M : Matrix (Fin 2) (Fin 2) ℤ} (hM : Unimodular M) {z : ℂ}
    (hz : (M 1 0 : ℂ) * z + (M 1 1 : ℂ) ≠ 0) :
    (mobius M z).im = 0 ↔ z.im = 0 := by
  rw [mobius_im M hz, div_eq_zero_iff]
  have hd : ‖(M 1 0 : ℂ) * z + (M 1 1 : ℂ)‖ ^ 2 ≠ 0 := by positivity
  have hdet : (M.det : ℝ) ≠ 0 := by exact_mod_cast hM.det_ne_zero
  simp [hd, hdet]

lemma mobius_invMat_denom (M : Matrix (Fin 2) (Fin 2) ℤ) {z : ℂ}
    (hz : (M 1 0 : ℂ) * z + (M 1 1 : ℂ) ≠ 0) :
    ((invMat M) 1 0 : ℂ) * mobius M z + ((invMat M) 1 1 : ℂ) =
      (M.det : ℂ) ^ 2 / ((M 1 0 : ℂ) * z + (M 1 1 : ℂ)) := by
  have hdet := det_fin_two M
  simp only [invMat, mobius, Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul]
  rw [eq_div_iff hz, add_mul, mul_assoc, div_mul_cancel₀ _ hz, hdet]
  push_cast
  ring

lemma mobius_invMat_denom_ne_zero {M : Matrix (Fin 2) (Fin 2) ℤ} (hM : Unimodular M) {z : ℂ}
    (hz : (M 1 0 : ℂ) * z + (M 1 1 : ℂ) ≠ 0) :
    ((invMat M) 1 0 : ℂ) * mobius M z + ((invMat M) 1 1 : ℂ) ≠ 0 := by
  rw [mobius_invMat_denom M hz]
  have hdet : (M.det : ℂ) ≠ 0 := by exact_mod_cast hM.det_ne_zero
  exact div_ne_zero (pow_ne_zero 2 hdet) hz

lemma mobius_invMat_comp {M : Matrix (Fin 2) (Fin 2) ℤ} (hM : Unimodular M) {z : ℂ}
    (hz : (M 1 0 : ℂ) * z + (M 1 1 : ℂ) ≠ 0) :
    mobius (invMat M) (mobius M z) = z := by
  have hdet := det_fin_two M
  have hsq : (M.det : ℂ) ^ 2 = 1 := by exact_mod_cast hM.det_sq
  have hnum :
      ((invMat M) 0 0 : ℂ) * mobius M z + ((invMat M) 0 1 : ℂ) =
        (M.det : ℂ) ^ 2 * z / ((M 1 0 : ℂ) * z + (M 1 1 : ℂ)) := by
    simp only [invMat, mobius, Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul]
    rw [eq_div_iff hz, add_mul, mul_assoc, div_mul_cancel₀ _ hz, hdet]
    push_cast
    ring
  change (((invMat M) 0 0 : ℂ) * mobius M z + ((invMat M) 0 1 : ℂ)) /
      (((invMat M) 1 0 : ℂ) * mobius M z + ((invMat M) 1 1 : ℂ)) = z
  rw [hnum, mobius_invMat_denom M hz, hsq, one_mul, div_div_div_cancel_right₀ hz, div_one]

/-! ### Orbit polynomial definition and algebraic properties -/

def rawOrbitPoly (f : P) (M : Matrix (Fin 2) (Fin 2) ℤ) : P :=
  homogEval f (C (M 1 1) * X - C (M 0 1)) (C (M 0 0) - C (M 1 0) * X)

def orbitPoly (f : P) (M : Matrix (Fin 2) (Fin 2) ℤ) : P :=
  if 0 < (rawOrbitPoly f M).leadingCoeff then rawOrbitPoly f M else -rawOrbitPoly f M

lemma aeval_rawOrbitPoly {R : Type*} [CommRing R] (f : P) (M : Matrix (Fin 2) (Fin 2) ℤ) (x : R) :
    aeval x (rawOrbitPoly f M) =
      homogEval f ((M 1 1 : R) * x - (M 0 1 : R)) ((M 0 0 : R) - (M 1 0 : R) * x) := by
  unfold rawOrbitPoly
  rw [show (aeval x : P →ₐ[ℤ] R) (homogEval f _ _) =
      (aeval x).toRingHom (homogEval f _ _) from rfl, homogEval_map]
  simp

lemma rawOrbitPoly_one (f : P) : rawOrbitPoly f 1 = f := by
  unfold rawOrbitPoly
  have h1 : (C ((1 : Matrix (Fin 2) (Fin 2) ℤ) 1 1) * X - C ((1 : Matrix (Fin 2) (Fin 2) ℤ) 0 1) : P) = X := by
    simp
  have h2 : (C ((1 : Matrix (Fin 2) (Fin 2) ℤ) 0 0) - C ((1 : Matrix (Fin 2) (Fin 2) ℤ) 1 0) * X : P) = 1 := by
    simp
  rw [h1, h2, homogEval_one, aeval_eq_sum_range]
  conv_rhs => rw [as_sum_range_C_mul_X_pow f]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [zsmul_eq_mul]

lemma rawOrbitPoly_natDegree_le (g : P) (M : Matrix (Fin 2) (Fin 2) ℤ) :
    (rawOrbitPoly g M).natDegree ≤ g.natDegree := by
  unfold rawOrbitPoly homogEval
  refine (natDegree_sum_le _ _).trans ?_
  rw [Finset.fold_max_le]
  refine ⟨Nat.zero_le _, fun i hi => ?_⟩
  have hle : i ≤ g.natDegree := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  have hlin1 : (C (M 1 1) * X - C (M 0 1) : P).natDegree ≤ 1 := by
    refine (natDegree_sub_le _ _).trans (max_le ?_ (by simp))
    exact (natDegree_C_mul_le _ _).trans (by simp)
  have hlin2 : (C (M 0 0) - C (M 1 0) * X : P).natDegree ≤ 1 := by
    refine (natDegree_sub_le _ _).trans (max_le (by simp) ?_)
    exact (natDegree_C_mul_le _ _).trans (by simp)
  have h1 : ((C (M 1 1) * X - C (M 0 1) : P) ^ i).natDegree ≤ i :=
    (natDegree_pow_le).trans (by simpa using Nat.mul_le_mul_left i hlin1)
  have h2 : ((C (M 0 0) - C (M 1 0) * X : P) ^ (g.natDegree - i)).natDegree ≤ g.natDegree - i :=
    (natDegree_pow_le).trans (by simpa using Nat.mul_le_mul_left (g.natDegree - i) hlin2)
  have h3 : ((g.coeff i : P) * (C (M 1 1) * X - C (M 0 1)) ^ i).natDegree ≤ i := by
    rw [show (g.coeff i : P) = C (g.coeff i) by simp]
    exact (natDegree_C_mul_le _ _).trans h1
  calc
    ((g.coeff i : P) * (C (M 1 1) * X - C (M 0 1)) ^ i *
        (C (M 0 0) - C (M 1 0) * X) ^ (g.natDegree - i)).natDegree
        ≤ ((g.coeff i : P) * (C (M 1 1) * X - C (M 0 1)) ^ i).natDegree +
            ((C (M 0 0) - C (M 1 0) * X) ^ (g.natDegree - i)).natDegree := natDegree_mul_le
    _ ≤ i + (g.natDegree - i) := Nat.add_le_add h3 h2
    _ = g.natDegree := Nat.add_sub_cancel' hle

private lemma coeff_linear_pow_top (a b : ℤ) (k : ℕ) :
    ((C a * X + C b) ^ k).coeff k = a ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hdeg : ((C a * X + C b) ^ k).natDegree ≤ k := by
      refine natDegree_pow_le.trans ?_
      have h1 : (C a * X + C b).natDegree ≤ 1 :=
        (natDegree_add_le _ _).trans (max_le ((natDegree_C_mul_le _ _).trans (by simp)) (by simp))
      simpa using Nat.mul_le_mul_left k h1
    rw [pow_succ, mul_add, coeff_add, coeff_mul_C,
      coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_of_le hdeg), zero_mul, add_zero,
      ← mul_assoc, coeff_mul_X, coeff_mul_C, ih, pow_succ]

lemma rawOrbitPoly_coeff_top (f : P) (M : Matrix (Fin 2) (Fin 2) ℤ) :
    (rawOrbitPoly f M).coeff f.natDegree = homogEval f (M 1 1) (-M 1 0) := by
  unfold rawOrbitPoly homogEval
  rw [finsetSum_coeff]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hle : i ≤ f.natDegree := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  have h1 : (C (M 1 1) * X - C (M 0 1) : P) = C (M 1 1) * X + C (-M 0 1) := by
    rw [map_neg, sub_eq_add_neg]
  have h2 : (C (M 0 0) - C (M 1 0) * X : P) = C (-M 1 0) * X + C (M 0 0) := by
    rw [map_neg, neg_mul, sub_eq_add_neg, add_comm]
  rw [show (f.coeff i : P) = C (f.coeff i) by simp, h1, h2, mul_assoc, coeff_C_mul]
  have hdeg1 : ((C (M 1 1) * X + C (-M 0 1)) ^ i).natDegree ≤ i := by
    refine natDegree_pow_le.trans ?_
    have h : (C (M 1 1) * X + C (-M 0 1) : P).natDegree ≤ 1 :=
      (natDegree_add_le _ _).trans
        (max_le ((natDegree_C_mul_le (M 1 1) X).trans natDegree_X_le) (by simp))
    simpa using Nat.mul_le_mul_left i h
  have hdeg2 : ((C (-M 1 0) * X + C (M 0 0)) ^ (f.natDegree - i)).natDegree ≤ f.natDegree - i := by
    refine natDegree_pow_le.trans ?_
    have h : (C (-M 1 0) * X + C (M 0 0) : P).natDegree ≤ 1 :=
      (natDegree_add_le _ _).trans
        (max_le ((natDegree_C_mul_le (-M 1 0) X).trans natDegree_X_le) (by simp))
    simpa using Nat.mul_le_mul_left (f.natDegree - i) h
  have hmul := coeff_mul_add_eq_of_natDegree_le hdeg1 hdeg2
  rw [Nat.add_sub_cancel' hle] at hmul
  rw [hmul, coeff_linear_pow_top, coeff_linear_pow_top, Int.cast_id, mul_assoc]

lemma irred_rational {f : P} (hf : Irreducible f) (hd : 0 < f.natDegree) :
    Irreducible (f.map (algebraMap ℤ ℚ)) :=
  (IsPrimitive.Int.irreducible_iff_irreducible_map_cast (hf.isPrimitive hd.ne')).mp hf

lemma irred_simple {f : P} (hf : Irreducible f) (hd : 0 < f.natDegree) :
    (f.aroots ℂ).Nodup := by
  rw [aroots_def, IsScalarTower.algebraMap_eq ℤ ℚ ℂ, ← map_map]
  exact nodup_roots (irred_rational hf hd).separable.map

lemma no_rational_root {f : P} (hf : Irreducible f) (hd : 2 ≤ f.natDegree) (q : ℚ) :
    aeval q f ≠ 0 := by
  intro h
  have hq : Irreducible (f.map (algebraMap ℤ ℚ)) := irred_rational hf (by omega)
  have hroot : (f.map (algebraMap ℤ ℚ)).IsRoot q := by
    rwa [IsRoot.def, eval_map_algebraMap]
  have hdvd : (X - C q) ∣ f.map (algebraMap ℤ ℚ) := dvd_iff_isRoot.mpr hroot
  have hnu : ¬ IsUnit (X - C q) := by
    intro hu
    have hdeg := natDegree_eq_zero_of_isUnit hu
    simp at hdeg
  obtain ⟨r, hr⟩ := hdvd
  rcases hq.isUnit_or_isUnit hr with hu | hu
  · exact hnu hu
  · have hdeg := congrArg natDegree hr
    rw [natDegree_map_eq_of_injective (FaithfulSMul.algebraMap_injective ℤ ℚ),
      natDegree_mul (X_sub_C_ne_zero q) hu.ne_zero, natDegree_X_sub_C,
      natDegree_eq_zero_of_isUnit hu] at hdeg
    omega

lemma homogEval_int_ne_zero {f : P} (hf : Irreducible f) (hd : 2 ≤ f.natDegree)
    {u v : ℤ} (huv : u ≠ 0 ∨ v ≠ 0) : homogEval f u v ≠ 0 := by
  intro h0
  by_cases hv : v = 0
  · subst hv
    have hu : u ≠ 0 := huv.resolve_right (not_not.mpr rfl)
    rw [homogEval_zero_right] at h0
    exact mul_ne_zero (leadingCoeff_ne_zero.mpr hf.ne_zero) (pow_ne_zero _ hu) h0
  · have hq0 : homogEval f (u : ℚ) (v : ℚ) = 0 := by
      have h := congrArg (algebraMap ℤ ℚ) h0
      rw [homogEval_map, map_zero] at h
      simpa using h
    rw [homogEval_div f (u : ℚ) (by exact_mod_cast hv : (v : ℚ) ≠ 0)] at hq0
    rcases mul_eq_zero.mp hq0 with h1 | h2
    · exact pow_ne_zero _ (by exact_mod_cast hv : (v : ℚ) ≠ 0) h1
    · exact no_rational_root hf hd ((u : ℚ) / (v : ℚ)) h2

lemma mobius_denom_ne_zero {f : P} (hf : Irreducible f) (hd : 2 ≤ f.natDegree)
    {M : Matrix (Fin 2) (Fin 2) ℤ} (hM : Unimodular M) {r : ℂ} (hr : r ∈ rootsOf f) :
    (M 1 0 : ℂ) * r + (M 1 1 : ℂ) ≠ 0 := by
  intro h0
  by_cases hc : M 1 0 = 0
  · have he : M 1 1 ≠ 0 := hM.row1_ne_zero.resolve_left (not_not.mpr hc)
    rw [hc] at h0
    simp only [Int.cast_zero, zero_mul, zero_add, Int.cast_eq_zero] at h0
    exact he h0
  · have hr_eq : r = ((-M 1 1 : ℚ) / (M 1 0 : ℚ) : ℂ) := by
      have hc' : (M 1 0 : ℂ) ≠ 0 := by exact_mod_cast hc
      have h1 : (M 1 0 : ℂ) * r = -(M 1 1 : ℂ) := eq_neg_of_add_eq_zero_left h0
      push_cast
      field_simp [hc']
      linear_combination h1
    have hroot : aeval r f = 0 := (mem_aroots.mp (Multiset.mem_toFinset.mp hr)).2
    have hq : aeval ((-M 1 1 : ℚ) / (M 1 0 : ℚ)) f = 0 := by
      apply FaithfulSMul.algebraMap_injective ℚ ℂ
      rw [map_zero, ← aeval_algebraMap_apply]
      simpa [hr_eq] using hroot
    exact no_rational_root hf hd ((-M 1 1 : ℚ) / (M 1 0 : ℚ)) hq

lemma rawOrbitPoly_natDegree {f : P} (hf : Irreducible f) (hd : 2 ≤ f.natDegree)
    {M : Matrix (Fin 2) (Fin 2) ℤ} (hM : Unimodular M) :
    (rawOrbitPoly f M).natDegree = f.natDegree := by
  apply le_antisymm (rawOrbitPoly_natDegree_le f M)
  apply le_natDegree_of_ne_zero
  rw [rawOrbitPoly_coeff_top]
  refine homogEval_int_ne_zero hf hd ?_
  rcases hM.row1_ne_zero with h | h
  · exact Or.inr (neg_ne_zero.mpr h)
  · exact Or.inl h

lemma rawOrbitPoly_leadingCoeff {f : P} (hf : Irreducible f) (hd : 2 ≤ f.natDegree)
    {M : Matrix (Fin 2) (Fin 2) ℤ} (hM : Unimodular M) :
    (rawOrbitPoly f M).leadingCoeff = homogEval f (M 1 1) (-M 1 0) := by
  rw [leadingCoeff, rawOrbitPoly_natDegree hf hd hM, rawOrbitPoly_coeff_top]

lemma rawOrbitPoly_ne_zero {f : P} (hf : Irreducible f) (hd : 2 ≤ f.natDegree)
    {M : Matrix (Fin 2) (Fin 2) ℤ} (hM : Unimodular M) :
    rawOrbitPoly f M ≠ 0 := by
  intro h0
  have h := rawOrbitPoly_natDegree hf hd hM
  rw [h0, natDegree_zero] at h
  omega

private lemma infinite_denom_nonzero {N : Matrix (Fin 2) (Fin 2) ℤ} (hN : Unimodular N) :
    {x : ℂ | (N 0 0 : ℂ) - (N 1 0 : ℂ) * x ≠ 0}.Infinite := by
  by_cases hc : N 1 0 = 0
  · have ha : (N 0 0 : ℂ) ≠ 0 := by
      exact_mod_cast hN.col0_ne_zero.resolve_right (not_not.mpr hc)
    have hset : {x : ℂ | (N 0 0 : ℂ) - (N 1 0 : ℂ) * x ≠ 0} = Set.univ := by
      ext x
      simp [hc, ha]
    rw [hset]
    exact Set.infinite_univ
  · have hc' : (N 1 0 : ℂ) ≠ 0 := by exact_mod_cast hc
    have hsub : ({(N 0 0 : ℂ) / (N 1 0 : ℂ)} : Set ℂ)ᶜ ⊆
        {x : ℂ | (N 0 0 : ℂ) - (N 1 0 : ℂ) * x ≠ 0} := by
      intro x hx h0
      apply hx
      simp only [Set.mem_singleton_iff]
      field_simp [hc']
      linear_combination -h0
    exact (Set.infinite_univ.sdiff (Set.finite_singleton _)).mono
      (by simpa [Set.compl_eq_univ_sdiff] using hsub)

lemma rawOrbitPoly_mul {g h : P} (hg : g ≠ 0) (hh : h ≠ 0)
    {N : Matrix (Fin 2) (Fin 2) ℤ} (hN : Unimodular N) :
    rawOrbitPoly (g * h) N = rawOrbitPoly g N * rawOrbitPoly h N := by
  apply Polynomial.map_injective (algebraMap ℤ ℂ) (FaithfulSMul.algebraMap_injective ℤ ℂ)
  rw [Polynomial.map_mul]
  apply Polynomial.eq_of_infinite_eval_eq
  refine (infinite_denom_nonzero hN).mono fun x hx => ?_
  change eval x ((rawOrbitPoly (g * h) N).map (algebraMap ℤ ℂ)) =
    eval x ((rawOrbitPoly g N).map (algebraMap ℤ ℂ) * (rawOrbitPoly h N).map (algebraMap ℤ ℂ))
  rw [eval_mul, eval_map_algebraMap, eval_map_algebraMap, eval_map_algebraMap,
    aeval_rawOrbitPoly, aeval_rawOrbitPoly, aeval_rawOrbitPoly,
    homogEval_div (g * h) _ hx, homogEval_div g _ hx, homogEval_div h _ hx,
    natDegree_mul hg hh, pow_add, map_mul]
  ring

lemma rawOrbitPoly_comp {f : P} {M N : Matrix (Fin 2) (Fin 2) ℤ}
    (hdeg : (rawOrbitPoly f M).natDegree = f.natDegree) (hN : Unimodular N) :
    rawOrbitPoly (rawOrbitPoly f M) N = rawOrbitPoly f (N * M) := by
  apply Polynomial.map_injective (algebraMap ℤ ℂ) (FaithfulSMul.algebraMap_injective ℤ ℂ)
  apply Polynomial.eq_of_infinite_eval_eq
  refine (infinite_denom_nonzero hN).mono fun x hx => ?_
  change eval x ((rawOrbitPoly (rawOrbitPoly f M) N).map (algebraMap ℤ ℂ)) =
    eval x ((rawOrbitPoly f (N * M)).map (algebraMap ℤ ℂ))
  rw [eval_map_algebraMap, eval_map_algebraMap, aeval_rawOrbitPoly, aeval_rawOrbitPoly,
    homogEval_div (rawOrbitPoly f M) _ hx, hdeg, aeval_rawOrbitPoly, ← homogEval_scale]
  set u : ℂ := (N 1 1 : ℂ) * x - (N 0 1 : ℂ)
  set v : ℂ := (N 0 0 : ℂ) - (N 1 0 : ℂ) * x
  have hv : v ≠ 0 := hx
  have harg1 :
      v * ((M 1 1 : ℂ) * (u / v) - (M 0 1 : ℂ)) =
        (((N * M) 1 1 : ℤ) : ℂ) * x - (((N * M) 0 1 : ℤ) : ℂ) := by
    rw [mul_sub, ← mul_assoc, mul_comm v (M 1 1 : ℂ), mul_assoc, mul_div_cancel₀ u hv]
    simp only [Matrix.mul_apply, Fin.sum_univ_two, u, v]
    push_cast
    ring
  have harg2 :
      v * ((M 0 0 : ℂ) - (M 1 0 : ℂ) * (u / v)) =
        (((N * M) 0 0 : ℤ) : ℂ) - (((N * M) 1 0 : ℤ) : ℂ) * x := by
    rw [mul_sub, ← mul_assoc, mul_comm v (M 1 0 : ℂ), mul_assoc, mul_div_cancel₀ u hv]
    simp only [Matrix.mul_apply, Fin.sum_univ_two, u, v]
    push_cast
    ring
  rw [harg1, harg2]

lemma rawOrbitPoly_inv {f : P} (hf : Irreducible f) (hd : 2 ≤ f.natDegree)
    {M : Matrix (Fin 2) (Fin 2) ℤ} (hM : Unimodular M) :
    rawOrbitPoly (rawOrbitPoly f M) (invMat M) = f := by
  rw [rawOrbitPoly_comp (rawOrbitPoly_natDegree hf hd hM) hM.inv, hM.invMat_mul, rawOrbitPoly_one]

lemma rawOrbitPoly_irreducible {f : P} (hf : Irreducible f) (hd : 2 ≤ f.natDegree)
    {M : Matrix (Fin 2) (Fin 2) ℤ} (hM : Unimodular M) :
    Irreducible (rawOrbitPoly f M) := by
  set p := rawOrbitPoly f M
  have hp_deg : p.natDegree = f.natDegree := rawOrbitPoly_natDegree hf hd hM
  have hp_ne : p ≠ 0 := rawOrbitPoly_ne_zero hf hd hM
  refine ⟨fun hu => by
    have h0 := natDegree_eq_zero_of_isUnit hu
    omega, ?_⟩
  intro g h hgh
  have hg : g ≠ 0 := left_ne_zero_of_mul (hgh ▸ hp_ne)
  have hh : h ≠ 0 := right_ne_zero_of_mul (hgh ▸ hp_ne)
  have hinv : f = rawOrbitPoly g (invMat M) * rawOrbitPoly h (invMat M) := by
    rw [← rawOrbitPoly_mul hg hh hM.inv, ← hgh, rawOrbitPoly_inv hf hd hM]
  have hdeg_sum :
      (rawOrbitPoly g (invMat M)).natDegree + (rawOrbitPoly h (invMat M)).natDegree =
        g.natDegree + h.natDegree := by
    have h1 := congrArg natDegree hinv
    have hg' : rawOrbitPoly g (invMat M) ≠ 0 := left_ne_zero_of_mul (hinv ▸ hf.ne_zero)
    have hh' : rawOrbitPoly h (invMat M) ≠ 0 := right_ne_zero_of_mul (hinv ▸ hf.ne_zero)
    rw [natDegree_mul hg' hh'] at h1
    have h2 := congrArg natDegree hgh
    rw [natDegree_mul hg hh, hp_deg] at h2
    omega
  have hle_g := rawOrbitPoly_natDegree_le g (invMat M)
  have hle_h := rawOrbitPoly_natDegree_le h (invMat M)
  have heq_g : (rawOrbitPoly g (invMat M)).natDegree = g.natDegree := by omega
  have heq_h : (rawOrbitPoly h (invMat M)).natDegree = h.natDegree := by omega
  rcases hf.isUnit_or_isUnit hinv with hu | hu
  · left
    have h0 : g.natDegree = 0 := by rw [← heq_g, natDegree_eq_zero_of_isUnit hu]
    have hraw : rawOrbitPoly g (invMat M) = g := by
      rw [rawOrbitPoly, homogEval_natDegree_zero h0, eq_C_of_natDegree_eq_zero h0]
      simp
    rwa [← hraw]
  · right
    have h0 : h.natDegree = 0 := by rw [← heq_h, natDegree_eq_zero_of_isUnit hu]
    have hraw : rawOrbitPoly h (invMat M) = h := by
      rw [rawOrbitPoly, homogEval_natDegree_zero h0, eq_C_of_natDegree_eq_zero h0]
      simp
    rwa [← hraw]

lemma orbitPoly_eq_raw_or_neg (f : P) (M : Matrix (Fin 2) (Fin 2) ℤ) :
    orbitPoly f M = rawOrbitPoly f M ∨ orbitPoly f M = -rawOrbitPoly f M := by
  unfold orbitPoly
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem orbitPoly_natDegree {f : P} (hf : Irreducible f) (hd : 2 ≤ f.natDegree)
    {M : Matrix (Fin 2) (Fin 2) ℤ} (hM : Unimodular M) :
    (orbitPoly f M).natDegree = f.natDegree := by
  rcases orbitPoly_eq_raw_or_neg f M with h | h <;>
    simp [h, rawOrbitPoly_natDegree hf hd hM]

theorem orbitPoly_leadingCoeff_pos {f : P} (hf : Irreducible f) (hd : 2 ≤ f.natDegree)
    {M : Matrix (Fin 2) (Fin 2) ℤ} (hM : Unimodular M) :
    0 < (orbitPoly f M).leadingCoeff := by
  unfold orbitPoly
  split_ifs with h
  · exact h
  · rw [leadingCoeff_neg, neg_pos]
    exact lt_of_le_of_ne (not_lt.mp h) (leadingCoeff_ne_zero.mpr (rawOrbitPoly_ne_zero hf hd hM))

theorem orbitPoly_leadingCoeff_abs {f : P} (hf : Irreducible f) (hd : 2 ≤ f.natDegree)
    {M : Matrix (Fin 2) (Fin 2) ℤ} (hM : Unimodular M) :
    (orbitPoly f M).leadingCoeff = |homogEval f (M 1 1) (-M 1 0)| := by
  have hlc := rawOrbitPoly_leadingCoeff hf hd hM
  unfold orbitPoly
  split_ifs with h
  · rw [hlc, abs_of_pos (hlc ▸ h)]
  · rw [leadingCoeff_neg, hlc, abs_of_nonpos (hlc ▸ not_lt.mp h)]

theorem orbitPoly_irreducible {f : P} (hf : Irreducible f) (hd : 2 ≤ f.natDegree)
    {M : Matrix (Fin 2) (Fin 2) ℤ} (hM : Unimodular M) :
    Irreducible (orbitPoly f M) := by
  have hr := rawOrbitPoly_irreducible hf hd hM
  rcases orbitPoly_eq_raw_or_neg f M with h | h
  · rwa [h]
  · rw [h]
    exact (Associated.neg_right_iff.mpr (Associated.refl _)).irreducible hr

theorem orbitPoly_isPrimitive {f : P} (hf : Irreducible f) (hd : 2 ≤ f.natDegree)
    {M : Matrix (Fin 2) (Fin 2) ℤ} (hM : Unimodular M) :
    (orbitPoly f M).IsPrimitive :=
  (orbitPoly_irreducible hf hd hM).isPrimitive (by rw [orbitPoly_natDegree hf hd hM]; omega)

theorem orbitPoly_factor {f : P} (hf : Irreducible f) (hd : 2 ≤ f.natDegree)
    {M : Matrix (Fin 2) (Fin 2) ℤ} (hM : Unimodular M) :
    Factor (orbitPoly f M) :=
  ⟨orbitPoly_irreducible hf hd hM,
   by rw [orbitPoly_natDegree hf hd hM]; omega,
   orbitPoly_leadingCoeff_pos hf hd hM⟩

lemma orbitPoly_eval_norm (f : P) (M : Matrix (Fin 2) (Fin 2) ℤ) (x : ℝ) :
    ‖aeval (x:ℂ) (orbitPoly f M)‖ =
      |homogEval f ((M 1 1 : ℝ) * x - (M 0 1 : ℝ)) ((M 0 0 : ℝ) - (M 1 0 : ℝ) * x)| := by
  have h1 : ‖aeval (x:ℂ) (orbitPoly f M)‖ = ‖aeval (x:ℂ) (rawOrbitPoly f M)‖ := by
    rcases orbitPoly_eq_raw_or_neg f M with h | h <;> simp [h]
  rw [h1, aeval_rawOrbitPoly]
  have hcast :
      homogEval f ((M 1 1 : ℂ) * (x : ℂ) - (M 0 1 : ℂ))
          ((M 0 0 : ℂ) - (M 1 0 : ℂ) * (x : ℂ)) =
        ((homogEval f ((M 1 1 : ℝ) * x - (M 0 1 : ℝ))
          ((M 0 0 : ℝ) - (M 1 0 : ℝ) * x) : ℝ) : ℂ) := by
    have hm := homogEval_map Complex.ofRealHom f ((M 1 1 : ℝ) * x - (M 0 1 : ℝ))
      ((M 0 0 : ℝ) - (M 1 0 : ℝ) * x)
    simpa using hm.symm
  rw [hcast, Complex.norm_real, Real.norm_eq_abs]

/-! ### Root bijection, leading coefficient product, discriminant, and splitting field -/

lemma aeval_orbitPoly_mobius {f : P} (hf : Irreducible f) (hd : 2 ≤ f.natDegree)
    {M : Matrix (Fin 2) (Fin 2) ℤ} (hM : Unimodular M) {r : ℂ} (hr : r ∈ rootsOf f) :
    aeval (mobius M r) (orbitPoly f M) = 0 := by
  have hden := mobius_denom_ne_zero hf hd hM hr
  have hraw : aeval (mobius M r) (rawOrbitPoly f M) = 0 := by
    rw [aeval_rawOrbitPoly]
    have hdet := det_fin_two M
    have h1 :
        (M 1 1 : ℂ) * mobius M r - (M 0 1 : ℂ) =
          ((M.det : ℂ) / ((M 1 0 : ℂ) * r + (M 1 1 : ℂ))) * r := by
      apply mul_right_cancel₀ hden
      unfold mobius
      rw [sub_mul, mul_assoc, div_mul_cancel₀ _ hden, mul_right_comm, div_mul_cancel₀ _ hden, hdet]
      push_cast
      ring
    have h2 :
        (M 0 0 : ℂ) - (M 1 0 : ℂ) * mobius M r =
          ((M.det : ℂ) / ((M 1 0 : ℂ) * r + (M 1 1 : ℂ))) * 1 := by
      apply mul_right_cancel₀ hden
      unfold mobius
      rw [sub_mul, mul_assoc, div_mul_cancel₀ _ hden, mul_one, div_mul_cancel₀ _ hden, hdet]
      push_cast
      ring
    rw [h1, h2, homogEval_scale, homogEval_one,
      (mem_aroots.mp (Multiset.mem_toFinset.mp hr)).2, mul_zero]
  rcases orbitPoly_eq_raw_or_neg f M with h | h <;> simp [h, hraw]

theorem orbitPoly_roots {f : P} (hf : Irreducible f) (hd : 2 ≤ f.natDegree)
    {M : Matrix (Fin 2) (Fin 2) ℤ} (hM : Unimodular M) :
    rootsOf (orbitPoly f M) = (rootsOf f).image (mobius M) := by
  have hF := orbitPoly_factor hf hd hM
  have hsub : (rootsOf f).image (mobius M) ⊆ rootsOf (orbitPoly f M) := by
    intro z hz
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hz
    exact Multiset.mem_toFinset.mpr
      (mem_aroots.mpr ⟨hF.irred.ne_zero, aeval_orbitPoly_mobius hf hd hM hr⟩)
  have hinj : Set.InjOn (mobius M) (rootsOf f : Set ℂ) := by
    intro r₁ hr₁ r₂ hr₂ heq
    have h1 := mobius_invMat_comp hM (mobius_denom_ne_zero hf hd hM hr₁)
    have h2 := mobius_invMat_comp hM (mobius_denom_ne_zero hf hd hM hr₂)
    rw [← h1, heq, h2]
  have hcard : ((rootsOf f).image (mobius M)).card = (rootsOf (orbitPoly f M)).card := by
    rw [Finset.card_image_of_injOn hinj, count_roots (irred_simple hf (by omega)),
      count_roots hF.simple, orbitPoly_natDegree hf hd hM]
  exact (Finset.eq_of_subset_of_card_le hsub hcard.ge).symm

theorem orbitPoly_leadingCoeff_prod {f : P} (hf : Irreducible f) (hd : 2 ≤ f.natDegree)
    {M : Matrix (Fin 2) (Fin 2) ℤ} (hM : Unimodular M) :
    ((orbitPoly f M).leadingCoeff : ℝ) =
      |(f.leadingCoeff : ℝ)| * ∏ t ∈ rootsOf f, ‖(M 1 0 : ℂ) * t + (M 1 1 : ℂ)‖ := by
  have habs := orbitPoly_leadingCoeff_abs hf hd hM
  have hC : ((homogEval f (M 1 1) (-M 1 0) : ℤ) : ℂ) =
      homogEval f (M 1 1 : ℂ) (-(M 1 0 : ℂ)) := by
    have h := homogEval_map (algebraMap ℤ ℂ) f (M 1 1) (-M 1 0)
    simpa using h
  have hprod := homogEval_complex_prod (irred_simple hf (by omega))
    (M 1 1 : ℂ) (-(M 1 0 : ℂ))
  have hnorm := congrArg norm (hC.trans hprod)
  rw [Complex.norm_intCast, norm_mul, Complex.norm_intCast, norm_prod] at hnorm
  have hlc_eq : ((orbitPoly f M).leadingCoeff : ℝ) =
      |((homogEval f (M 1 1) (-M 1 0) : ℤ) : ℝ)| := by
    exact_mod_cast habs
  rw [hlc_eq, hnorm]
  congr 1
  refine Finset.prod_congr rfl fun t _ => ?_
  congr 1
  ring

private lemma discr_complex_eq {p : P} (hp : p ≠ 0) (hpos : 0 < p.natDegree)
    (hn : (p.aroots ℂ).Nodup) :
    ((p.discr : ℤ) : ℂ) * (-1) ^ (p.natDegree * (p.natDegree - 1) / 2) =
      (p.leadingCoeff : ℂ) ^ (2 * p.natDegree - 2) *
        ∏ z ∈ rootsOf p, ∏ w ∈ (rootsOf p).erase z, (z - w) := by
  let φ := algebraMap ℤ ℂ
  have hφ : Function.Injective φ := FaithfulSMul.algebraMap_injective ℤ ℂ
  have hr := resultant_eq_prod_eval (p.map φ) ((derivative p).map φ) (p.natDegree - 1)
    (natDegree_map_le.trans (natDegree_derivative_le p)) (IsAlgClosed.splits _)
  rw [natDegree_map_eq_of_injective hφ, resultant_map_map, leadingCoeff_map_of_injective hφ,
    resultant_deriv (natDegree_pos_iff_degree_pos.mp hpos)] at hr
  unfold φ at hr
  simp only [eval_map_algebraMap, map_mul, map_pow, map_neg, map_one] at hr
  have hderiv :
      ((p.aroots ℂ).map fun z => aeval z (derivative p)).prod =
        (p.leadingCoeff : ℂ) ^ p.natDegree *
          ∏ z ∈ rootsOf p, ∏ w ∈ (rootsOf p).erase z, (z - w) := by
    have h1 :
        ((p.aroots ℂ).map fun z => aeval z (derivative p)).prod =
          ∏ z ∈ rootsOf p, aeval z (derivative p) := by
      change ((p.aroots ℂ).map fun z => aeval z (derivative p)).prod =
        (((p.aroots ℂ).toFinset.val).map fun z => aeval z (derivative p)).prod
      rw [Multiset.toFinset_val, Multiset.dedup_eq_self.mpr hn]
    rw [h1]
    have h2 :
        ∏ z ∈ rootsOf p, aeval z (derivative p) =
          ∏ z ∈ rootsOf p, ((p.leadingCoeff : ℂ) * ∏ w ∈ (rootsOf p).erase z, (z - w)) := by
      refine Finset.prod_congr rfl fun z hz => ?_
      rw [fact_deriv p z (Multiset.mem_toFinset.mp hz)]
      congr 1
      change (((p.aroots ℂ).erase z).map fun w => z - w).prod =
        ((((rootsOf p).erase z).val).map fun w => z - w).prod
      congr 1
      rw [rootsOf, Finset.erase_val, Multiset.toFinset_val, Multiset.dedup_eq_self.mpr hn]
    rw [h2, Finset.prod_mul_distrib, Finset.prod_const, count_roots hn]
  rw [hderiv] at hr
  have hlc : (p.leadingCoeff : ℂ) ≠ 0 := lc_ne hp
  apply mul_left_cancel₀ hlc
  have hexp : 1 + (2 * p.natDegree - 2) = (p.natDegree - 1) + p.natDegree := by omega
  calc
    (p.leadingCoeff : ℂ) * (((p.discr : ℤ) : ℂ) * (-1) ^ (p.natDegree * (p.natDegree - 1) / 2))
        = (-1) ^ (p.natDegree * (p.natDegree - 1) / 2) * (p.leadingCoeff : ℂ) * (p.discr : ℂ) := by
            ring
    _ = (p.leadingCoeff : ℂ) ^ (p.natDegree - 1) *
          ((p.leadingCoeff : ℂ) ^ p.natDegree *
            ∏ z ∈ rootsOf p, ∏ w ∈ (rootsOf p).erase z, (z - w)) := hr
    _ = (p.leadingCoeff : ℂ) ^ ((p.natDegree - 1) + p.natDegree) *
          ∏ z ∈ rootsOf p, ∏ w ∈ (rootsOf p).erase z, (z - w) := by
            rw [← mul_assoc, ← pow_add]
    _ = (p.leadingCoeff : ℂ) *
          ((p.leadingCoeff : ℂ) ^ (2 * p.natDegree - 2) *
            ∏ z ∈ rootsOf p, ∏ w ∈ (rootsOf p).erase z, (z - w)) := by
            rw [← hexp, pow_add, pow_one, mul_assoc]

theorem orbitPoly_discr {f : P} (hf : Irreducible f) (hd : 2 ≤ f.natDegree)
    {M : Matrix (Fin 2) (Fin 2) ℤ} (hM : Unimodular M) :
    (orbitPoly f M).discr = f.discr := by
  set P := orbitPoly f M
  have hF := orbitPoly_factor hf hd hM
  have hdeg : P.natDegree = f.natDegree := orbitPoly_natDegree hf hd hM
  have hroots : rootsOf P = (rootsOf f).image (mobius M) := orbitPoly_roots hf hd hM
  have hinj : Set.InjOn (mobius M) (rootsOf f : Set ℂ) := by
    intro r₁ hr₁ r₂ hr₂ heq
    have h1 := mobius_invMat_comp hM (mobius_denom_ne_zero hf hd hM hr₁)
    have h2 := mobius_invMat_comp hM (mobius_denom_ne_zero hf hd hM hr₂)
    rw [← h1, heq, h2]
  have hP := discr_complex_eq hF.irred.ne_zero hF.degree hF.simple
  have hf' := discr_complex_eq hf.ne_zero (by omega) (irred_simple hf (by omega))
  rw [hdeg] at hP
  -- Leading coefficient relation in ℂ (up to sign σ = ±1)
  have hlc_rel :
      (P.leadingCoeff : ℂ) ^ (2 * f.natDegree - 2) =
        (f.leadingCoeff : ℂ) ^ (2 * f.natDegree - 2) *
          (∏ t ∈ rootsOf f, ((M 1 0 : ℂ) * t + (M 1 1 : ℂ))) ^ (2 * f.natDegree - 2) := by
    have hC : ((homogEval f (M 1 1) (-M 1 0) : ℤ) : ℂ) =
        (f.leadingCoeff : ℂ) * ∏ t ∈ rootsOf f, ((M 1 0 : ℂ) * t + (M 1 1 : ℂ)) := by
      have h1 : ((homogEval f (M 1 1) (-M 1 0) : ℤ) : ℂ) =
          homogEval f (M 1 1 : ℂ) (-(M 1 0 : ℂ)) := by
        simpa using homogEval_map (algebraMap ℤ ℂ) f (M 1 1) (-M 1 0)
      rw [h1, homogEval_complex_prod (irred_simple hf (by omega))]
      congr 1
      refine Finset.prod_congr rfl fun t _ => by ring
    have heven : Even (2 * f.natDegree - 2) := ⟨f.natDegree - 1, by omega⟩
    have hP_lc : (P.leadingCoeff : ℂ) = ((homogEval f (M 1 1) (-M 1 0) : ℤ) : ℂ) ∨
        (P.leadingCoeff : ℂ) = -((homogEval f (M 1 1) (-M 1 0) : ℤ) : ℂ) := by
      rcases orbitPoly_eq_raw_or_neg f M with h | h
      · left
        change ((orbitPoly f M).leadingCoeff : ℂ) = _
        rw [h, rawOrbitPoly_leadingCoeff hf hd hM]
      · right
        change ((orbitPoly f M).leadingCoeff : ℂ) = _
        rw [h, leadingCoeff_neg, rawOrbitPoly_leadingCoeff hf hd hM, Int.cast_neg]
    rcases hP_lc with h | h
    · rw [h, hC, mul_pow]
    · rw [h, heven.neg_pow, hC, mul_pow]
  -- Double product reindexing
  let denom (t : ℂ) : ℂ := (M 1 0 : ℂ) * t + (M 1 1 : ℂ)
  have hden_ne : ∀ t ∈ rootsOf f, denom t ≠ 0 := fun t ht => mobius_denom_ne_zero hf hd hM ht
  have hprod_eq :
      ∏ z ∈ rootsOf P, ∏ w ∈ (rootsOf P).erase z, (z - w) =
        (∏ t ∈ rootsOf f, ∏ s ∈ (rootsOf f).erase t, (t - s)) /
          (∏ t ∈ rootsOf f, denom t) ^ (2 * f.natDegree - 2) := by
    rw [hroots, Finset.prod_image hinj]
    have hinner : ∀ t ∈ rootsOf f,
        ∏ w ∈ ((rootsOf f).image (mobius M)).erase (mobius M t), (mobius M t - w) =
          ∏ s ∈ (rootsOf f).erase t,
            ((M.det : ℂ) * (t - s) / (denom t * denom s)) := by
      intro t ht
      have herase : ((rootsOf f).image (mobius M)).erase (mobius M t) =
          ((rootsOf f).erase t).image (mobius M) := by
        ext w
        simp only [Finset.mem_erase, Finset.mem_image]
        constructor
        · rintro ⟨hne, s, hs, rfl⟩
          exact ⟨s, ⟨fun h => hne (h ▸ rfl), hs⟩, rfl⟩
        · rintro ⟨s, ⟨hne, hs⟩, rfl⟩
          exact ⟨fun h => hne (hinj hs ht h), s, hs, rfl⟩
      rw [herase, Finset.prod_image (hinj.mono (by intro x hx; exact Finset.mem_of_mem_erase hx))]
      refine Finset.prod_congr rfl fun s hs => ?_
      exact mobius_sub M (hden_ne t ht) (hden_ne s (Finset.mem_of_mem_erase hs))
    rw [Finset.prod_congr rfl hinner]
    have hcard : (rootsOf f).card = f.natDegree := count_roots (irred_simple hf (by omega))
    have hsplit :
        ∏ t ∈ rootsOf f, ∏ s ∈ (rootsOf f).erase t, ((M.det : ℂ) * (t - s) / (denom t * denom s)) =
          (∏ t ∈ rootsOf f, ∏ s ∈ (rootsOf f).erase t, ((M.det : ℂ) * (t - s))) /
            (∏ t ∈ rootsOf f, ∏ s ∈ (rootsOf f).erase t, (denom t * denom s)) := by
      simp_rw [Finset.prod_div_distrib]
    rw [hsplit]
    have hnum :
        ∏ t ∈ rootsOf f, ∏ s ∈ (rootsOf f).erase t, ((M.det : ℂ) * (t - s)) =
          ∏ t ∈ rootsOf f, ∏ s ∈ (rootsOf f).erase t, (t - s) := by
      have h1 :
          ∏ t ∈ rootsOf f, ∏ s ∈ (rootsOf f).erase t, ((M.det : ℂ) * (t - s)) =
            (M.det : ℂ) ^ (f.natDegree * (f.natDegree - 1)) *
              ∏ t ∈ rootsOf f, ∏ s ∈ (rootsOf f).erase t, (t - s) := by
        simp_rw [Finset.prod_mul_distrib, Finset.prod_const]
        congr 1
        have heq : ∀ t ∈ rootsOf f, ((rootsOf f).erase t).card = f.natDegree - 1 := fun t ht => by
          rw [Finset.card_erase_of_mem ht, hcard]
        rw [Finset.prod_congr rfl fun t ht => by rw [heq t ht], Finset.prod_const, hcard,
          ← pow_mul, mul_comm]
      rw [h1]
      have heven : Even (f.natDegree * (f.natDegree - 1)) := by
        rcases Nat.even_or_odd f.natDegree with ⟨k, hk⟩ | ⟨k, hk⟩
        · exact ⟨k * (f.natDegree - 1), by rw [hk]; ring⟩
        · exact ⟨f.natDegree * k, by rw [show f.natDegree - 1 = k + k by omega, mul_add]⟩
      obtain ⟨m, hm⟩ := heven
      have hdet1 : (M.det : ℂ) ^ (f.natDegree * (f.natDegree - 1)) = 1 := by
        rw [hm, ← two_mul, pow_mul, show (M.det : ℂ) ^ 2 = 1 by exact_mod_cast hM.det_sq, one_pow]
      rw [hdet1, one_mul]
    have hden_prod :
        ∏ t ∈ rootsOf f, ∏ s ∈ (rootsOf f).erase t, (denom t * denom s) =
          (∏ t ∈ rootsOf f, denom t) ^ (2 * f.natDegree - 2) := by
      simp_rw [Finset.prod_mul_distrib]
      have hleft :
          ∏ t ∈ rootsOf f, ∏ _s ∈ (rootsOf f).erase t, denom t =
            (∏ t ∈ rootsOf f, denom t) ^ (f.natDegree - 1) := by
        rw [← Finset.prod_pow]
        refine Finset.prod_congr rfl fun t ht => ?_
        rw [Finset.prod_const, Finset.card_erase_of_mem ht, hcard]
      have hright :
          ∏ t ∈ rootsOf f, ∏ s ∈ (rootsOf f).erase t, denom s =
            (∏ t ∈ rootsOf f, denom t) ^ (f.natDegree - 1) := by
        have hstep : ∀ t ∈ rootsOf f,
            (∏ s ∈ (rootsOf f).erase t, denom s) * denom t = ∏ s ∈ rootsOf f, denom s :=
          fun t ht => Finset.prod_erase_mul (rootsOf f) denom ht
        have hall :
            (∏ t ∈ rootsOf f, ∏ s ∈ (rootsOf f).erase t, denom s) * (∏ t ∈ rootsOf f, denom t) =
              (∏ t ∈ rootsOf f, denom t) ^ f.natDegree := by
          rw [← Finset.prod_mul_distrib, Finset.prod_congr rfl hstep, Finset.prod_const, hcard]
        have hne : (∏ t ∈ rootsOf f, denom t) ≠ 0 := Finset.prod_ne_zero_iff.mpr hden_ne
        apply mul_right_cancel₀ hne
        rw [hall, ← pow_succ, Nat.sub_add_cancel (by omega)]
      rw [hleft, hright, ← pow_add, show f.natDegree - 1 + (f.natDegree - 1) = 2 * f.natDegree - 2 by omega]
    rw [hnum, hden_prod]
  -- Combine
  have hden_pow_ne : (∏ t ∈ rootsOf f, denom t) ^ (2 * f.natDegree - 2) ≠ 0 :=
    pow_ne_zero _ (Finset.prod_ne_zero_iff.mpr hden_ne)
  rw [hlc_rel, hprod_eq] at hP
  have hcancel :
      (f.leadingCoeff : ℂ) ^ (2 * f.natDegree - 2) *
          (∏ t ∈ rootsOf f, denom t) ^ (2 * f.natDegree - 2) *
          ((∏ t ∈ rootsOf f, ∏ s ∈ (rootsOf f).erase t, (t - s)) /
            (∏ t ∈ rootsOf f, denom t) ^ (2 * f.natDegree - 2)) =
        (f.leadingCoeff : ℂ) ^ (2 * f.natDegree - 2) *
          ∏ t ∈ rootsOf f, ∏ s ∈ (rootsOf f).erase t, (t - s) := by
    field_simp [hden_pow_ne]
  rw [hcancel, ← hf'] at hP
  have hsign : ((-1 : ℂ) ^ (f.natDegree * (f.natDegree - 1) / 2)) ≠ 0 :=
    pow_ne_zero _ (by norm_num)
  have hdiscr_C : ((P.discr : ℤ) : ℂ) = ((f.discr : ℤ) : ℂ) := mul_right_cancel₀ hsign hP
  exact Int.cast_injective hdiscr_C

private lemma mobius_mem_intermediateField (M : Matrix (Fin 2) (Fin 2) ℤ)
    (L : IntermediateField ℚ ℂ) {z : ℂ} (hz : z ∈ L) : mobius M z ∈ L := by
  unfold mobius
  have hi : ∀ n : ℤ, (n : ℂ) ∈ L := fun n => by
    have : (n : ℂ) = algebraMap ℚ ℂ (n : ℚ) := by simp
    rw [this]
    exact L.algebraMap_mem _
  exact L.div_mem (L.add_mem (L.mul_mem (hi _) hz) (hi _))
    (L.add_mem (L.mul_mem (hi _) hz) (hi _))

theorem orbitPoly_adjoin_root {f : P} (hf : Irreducible f) (hd : 2 ≤ f.natDegree)
    {M : Matrix (Fin 2) (Fin 2) ℤ} (hM : Unimodular M) {r : ℂ} (hr : r ∈ rootsOf f) :
    IntermediateField.adjoin ℚ ({mobius M r} : Set ℂ) =
      IntermediateField.adjoin ℚ ({r} : Set ℂ) := by
  apply le_antisymm
  · rw [IntermediateField.adjoin_le_iff]
    intro x hx
    rw [Set.mem_singleton_iff.mp hx]
    exact mobius_mem_intermediateField M _ (IntermediateField.subset_adjoin ℚ {r} rfl)
  · rw [IntermediateField.adjoin_le_iff]
    intro x hx
    rw [Set.mem_singleton_iff.mp hx]
    have hmem : mobius (invMat M) (mobius M r) ∈ IntermediateField.adjoin ℚ ({mobius M r} : Set ℂ) :=
      mobius_mem_intermediateField (invMat M) _ (IntermediateField.subset_adjoin ℚ {mobius M r} rfl)
    rwa [mobius_invMat_comp hM (mobius_denom_ne_zero hf hd hM hr)] at hmem

theorem orbitPoly_splittingField_eq {f : P} (hf : Irreducible f) (hd : 2 ≤ f.natDegree)
    {M : Matrix (Fin 2) (Fin 2) ℤ} (hM : Unimodular M) :
    IntermediateField.adjoin ℚ (rootsOf (orbitPoly f M) : Set ℂ) =
      IntermediateField.adjoin ℚ (rootsOf f : Set ℂ) := by
  rw [orbitPoly_roots hf hd hM]
  apply le_antisymm
  · rw [IntermediateField.adjoin_le_iff]
    intro z hz
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hz)
    exact mobius_mem_intermediateField M _
      (IntermediateField.subset_adjoin ℚ (rootsOf f : Set ℂ) (Finset.mem_coe.mpr hr))
  · rw [IntermediateField.adjoin_le_iff]
    intro r hr
    have hr' : r ∈ rootsOf f := Finset.mem_coe.mp hr
    rw [← mobius_invMat_comp hM (mobius_denom_ne_zero hf hd hM hr')]
    exact mobius_mem_intermediateField (invMat M) _
      (IntermediateField.subset_adjoin ℚ _
        (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hr')))

private lemma rootSet_map_eq_rootsOf (p : P) :
    ((p.map (algebraMap ℤ ℚ)).rootSet ℂ : Set ℂ) = (rootsOf p : Set ℂ) := by
  ext z
  simp only [rootSet, rootsOf, aroots_def, map_map, ← IsScalarTower.algebraMap_eq ℤ ℚ ℂ,
    Finset.mem_coe, Multiset.mem_toFinset]

theorem orbitPoly_splittingField_equiv {f : P} (hf : Irreducible f) (hd : 2 ≤ f.natDegree)
    {M : Matrix (Fin 2) (Fin 2) ℤ} (hM : Unimodular M) :
    Nonempty (((orbitPoly f M).map (algebraMap ℤ ℚ)).SplittingField ≃ₐ[ℚ]
      (f.map (algebraMap ℤ ℚ)).SplittingField) := by
  set pQ := (orbitPoly f M).map (algebraMap ℤ ℚ)
  set fQ := f.map (algebraMap ℤ ℚ)
  have heq : IntermediateField.adjoin ℚ (pQ.rootSet ℂ) =
      IntermediateField.adjoin ℚ (fQ.rootSet ℂ) := by
    rw [rootSet_map_eq_rootsOf, rootSet_map_eq_rootsOf]
    exact orbitPoly_splittingField_eq hf hd hM
  have : pQ.IsSplittingField ℚ (IntermediateField.adjoin ℚ (pQ.rootSet ℂ)) :=
    IntermediateField.adjoin_rootSet_isSplittingField (IsAlgClosed.splits _)
  have : fQ.IsSplittingField ℚ (IntermediateField.adjoin ℚ (fQ.rootSet ℂ)) :=
    IntermediateField.adjoin_rootSet_isSplittingField (IsAlgClosed.splits _)
  let e1 : IntermediateField.adjoin ℚ (pQ.rootSet ℂ) ≃ₐ[ℚ] pQ.SplittingField :=
    IsSplittingField.algEquiv _ pQ
  let e2 : IntermediateField.adjoin ℚ (fQ.rootSet ℂ) ≃ₐ[ℚ] fQ.SplittingField :=
    IsSplittingField.algEquiv _ fQ
  let e12 : IntermediateField.adjoin ℚ (pQ.rootSet ℂ) ≃ₐ[ℚ]
      IntermediateField.adjoin ℚ (fQ.rootSet ℂ) :=
    IntermediateField.equivOfEq heq
  exact ⟨(e1.symm.trans e12).trans e2⟩

def realRootCount (f : P) : ℕ := ((rootsOf f).filter (fun z => z.im = 0)).card

theorem orbitPoly_realRootCount {f : P} (hf : Irreducible f) (hd : 2 ≤ f.natDegree)
    {M : Matrix (Fin 2) (Fin 2) ℤ} (hM : Unimodular M) :
    realRootCount (orbitPoly f M) = realRootCount f := by
  unfold realRootCount
  rw [orbitPoly_roots hf hd hM]
  have hfilt :
      ((rootsOf f).image (mobius M)).filter (fun z => z.im = 0) =
        ((rootsOf f).filter (fun z => z.im = 0)).image (mobius M) := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨⟨r, hr, rfl⟩, him⟩
      exact ⟨r, ⟨hr, (mobius_im_eq_zero_iff hM (mobius_denom_ne_zero hf hd hM hr)).mp him⟩, rfl⟩
    · rintro ⟨r, ⟨hr, him⟩, rfl⟩
      exact ⟨⟨r, hr, rfl⟩, (mobius_im_eq_zero_iff hM (mobius_denom_ne_zero hf hd hM hr)).mpr him⟩
  rw [hfilt]
  refine Finset.card_image_of_injOn fun r₁ hr₁ r₂ hr₂ heq => ?_
  have hr₁' := (Finset.mem_filter.mp hr₁).1
  have hr₂' := (Finset.mem_filter.mp hr₂).1
  have h1 := mobius_invMat_comp hM (mobius_denom_ne_zero hf hd hM hr₁')
  have h2 := mobius_invMat_comp hM (mobius_denom_ne_zero hf hd hM hr₂')
  rw [← h1, heq, h2]

/-! ### Admissibility on `[0, 1]` -/

def Admissible (f : P) (M : Matrix (Fin 2) (Fin 2) ℤ) : Prop :=
  Unimodular M ∧ ∀ x ∈ I, aeval (x:ℂ) (orbitPoly f M) ≠ 0

theorem avoid_I_iff {f : P} (hf : Irreducible f) (hd : 2 ≤ f.natDegree)
    {M : Matrix (Fin 2) (Fin 2) ℤ} (hM : Unimodular M) :
    (∀ x ∈ I, aeval (x:ℂ) (orbitPoly f M) ≠ 0) ↔
      ∀ r ∈ rootsOf f, r.im = 0 → mobiusR M r.re ∉ I := by
  have hF := orbitPoly_factor hf hd hM
  have hroots := orbitPoly_roots hf hd hM
  constructor
  · intro hn r hr him hmem
    have hrc : r = (r.re : ℂ) := Complex.ext rfl (by simp [him])
    have hmem_roots : (mobiusR M r.re : ℂ) ∈ rootsOf (orbitPoly f M) := by
      rw [hroots, ← mobius_ofReal, ← hrc]
      exact Finset.mem_image_of_mem _ hr
    exact hn (mobiusR M r.re) hmem
      (mem_aroots.mp (Multiset.mem_toFinset.mp hmem_roots)).2
  · intro hn x hx h0
    have hmem : (x : ℂ) ∈ rootsOf (orbitPoly f M) :=
      Multiset.mem_toFinset.mpr (mem_aroots.mpr ⟨hF.irred.ne_zero, h0⟩)
    rw [hroots] at hmem
    obtain ⟨r, hr, hrx⟩ := Finset.mem_image.mp hmem
    have him : r.im = 0 := by
      rw [← mobius_im_eq_zero_iff hM (mobius_denom_ne_zero hf hd hM hr), hrx]
      simp
    have hrc : r = (r.re : ℂ) := Complex.ext rfl (by simp [him])
    rw [hrc, mobius_ofReal] at hrx
    have hreal : mobiusR M r.re = x := Complex.ofReal_injective hrx
    exact hn r hr him (hreal ▸ hx)

theorem avoid_I_iff_complex {f : P} (hf : Irreducible f) (hd : 2 ≤ f.natDegree)
    {M : Matrix (Fin 2) (Fin 2) ℤ} (hM : Unimodular M) :
    (∀ x ∈ I, aeval (x:ℂ) (orbitPoly f M) ≠ 0) ↔
      ∀ r ∈ rootsOf f, mobius M r ∉ ((fun x : ℝ => (x : ℂ)) '' I) := by
  rw [avoid_I_iff hf hd hM]
  constructor
  · rintro h r hr ⟨x, hx, hrx⟩
    have him : r.im = 0 := by
      rw [← mobius_im_eq_zero_iff hM (mobius_denom_ne_zero hf hd hM hr), ← hrx]
      simp
    have hrc : r = (r.re : ℂ) := Complex.ext rfl (by simp [him])
    rw [hrc, mobius_ofReal] at hrx
    exact h r hr him (Complex.ofReal_injective hrx.symm ▸ hx)
  · intro h r hr him hmem
    have hrc : r = (r.re : ℂ) := Complex.ext rfl (by simp [him])
    exact h r hr ⟨mobiusR M r.re, hmem, by dsimp only; rw [← mobius_ofReal, ← hrc]⟩

theorem exists_admissible {f : P} (hf : Irreducible f) (hd : 2 ≤ f.natDegree) :
    ∃ M : Matrix (Fin 2) (Fin 2) ℤ, Admissible f M := by
  let B : ℝ := (rootsOf f).sup'
    (by
      rw [Finset.nonempty_iff_ne_empty]
      intro h
      have hc := count_roots (irred_simple hf (by omega))
      rw [h, Finset.card_empty] at hc
      omega)
    (fun r => |r.re|)
  obtain ⟨n, hn⟩ := exists_nat_gt (B + 2)
  let M : Matrix (Fin 2) (Fin 2) ℤ := !![1, (n : ℤ); 0, 1]
  have hM : Unimodular M := by
    simp [Unimodular, M, Matrix.det_fin_two]
  refine ⟨M, hM, (avoid_I_iff hf hd hM).mpr ?_⟩
  intro r hr _ hmem
  have hle : |r.re| ≤ B := Finset.le_sup' (fun z : ℂ => |z.re|) hr
  have hre : -B ≤ r.re := neg_le_of_abs_le hle
  have hmob : mobiusR M r.re = r.re + (n : ℝ) := by
    simp [mobiusR, M]
  rw [hmob] at hmem
  linarith [hmem.2]

#print axioms disk_product_log
#print axioms disk_product
#print axioms orbitPoly_natDegree
#print axioms orbitPoly_leadingCoeff_pos
#print axioms orbitPoly_irreducible
#print axioms orbitPoly_isPrimitive
#print axioms orbitPoly_factor
#print axioms orbitPoly_roots
#print axioms orbitPoly_leadingCoeff_prod
#print axioms orbitPoly_discr
#print axioms orbitPoly_adjoin_root
#print axioms orbitPoly_splittingField_eq
#print axioms orbitPoly_splittingField_equiv
#print axioms orbitPoly_realRootCount
#print axioms avoid_I_iff
#print axioms avoid_I_iff_complex
#print axioms exists_admissible
end NeonOrbitAction
