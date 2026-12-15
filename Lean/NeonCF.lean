import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
Regular continued fractions for an irrational real number `β`,
its convergents `(p_j, q_j)`, complete quotients `τ_j`, determinant
identities, and the finite-cutoff lattice lower bound (18) of
`BoundedQuotients.md`.
-/

noncomputable section
open Real Filter
open scoped Classical

namespace NeonCF

/-- Complete quotient / Gauss-map iterate starting at `β`:
`rem β 0 = β`, `rem β (n + 1) = (rem β n - ⌊rem β n⌋)⁻¹`. -/
def rem (β : ℝ) : ℕ → ℝ
  | 0 => β
  | n + 1 => (rem β n - (⌊rem β n⌋ : ℝ))⁻¹

/-- Partial quotients `b_n = ⌊rem β n⌋`, with `b_0 = ⌊β⌋` and `b_{n+1} ≥ 1`. -/
def b (β : ℝ) (n : ℕ) : ℤ := ⌊rem β n⌋

/-- Complete quotient `τ_j = [b_{j+1}; b_{j+2}, ...] = rem β (j + 1) > 1`. -/
def tau (β : ℝ) (j : ℕ) : ℝ := rem β (j + 1)

/-- Shifted numerator sequence `pp 0 = 1`, `pp 1 = b_0`, `pp (j+2) = b_{j+1} * pp (j+1) + pp j`. -/
def pAux (β : ℝ) : ℕ → ℤ
  | 0 => 1
  | 1 => b β 0
  | j + 2 => b β (j + 1) * pAux β (j + 1) + pAux β j

/-- Shifted denominator sequence `qq 0 = 0`, `qq 1 = 1`, `qq (j+2) = b_{j+1} * qq (j+1) + qq j`. -/
def qAux (β : ℝ) : ℕ → ℤ
  | 0 => 0
  | 1 => 1
  | j + 2 => b β (j + 1) * qAux β (j + 1) + qAux β j

/-- Convergent numerator `p_j` (`j ≥ 0`), with `p_0 = ⌊β⌋`. -/
def p (β : ℝ) (j : ℕ) : ℤ := pAux β (j + 1)

/-- Convergent denominator `q_j` (`j ≥ 0`), with `q_0 = 1`. -/
def q (β : ℝ) (j : ℕ) : ℤ := qAux β (j + 1)

/-- Previous convergent numerator `p_{j-1}`, with `p_{-1} = 1`. -/
def pPrev (β : ℝ) (j : ℕ) : ℤ := pAux β j

/-- Previous convergent denominator `q_{j-1}`, with `q_{-1} = 0`. -/
def qPrev (β : ℝ) (j : ℕ) : ℤ := qAux β j

@[simp] lemma rem_zero (β : ℝ) : rem β 0 = β := rfl
@[simp] lemma rem_succ (β : ℝ) (n : ℕ) : rem β (n + 1) = (rem β n - (b β n : ℝ))⁻¹ := rfl
@[simp] lemma tau_def (β : ℝ) (j : ℕ) : tau β j = rem β (j + 1) := rfl

@[simp] lemma pPrev_zero (β : ℝ) : pPrev β 0 = 1 := rfl
@[simp] lemma qPrev_zero (β : ℝ) : qPrev β 0 = 0 := rfl
@[simp] lemma p_zero (β : ℝ) : p β 0 = b β 0 := rfl
@[simp] lemma q_zero (β : ℝ) : q β 0 = 1 := rfl
@[simp] lemma pPrev_succ (β : ℝ) (j : ℕ) : pPrev β (j + 1) = p β j := rfl
@[simp] lemma qPrev_succ (β : ℝ) (j : ℕ) : qPrev β (j + 1) = q β j := rfl

lemma p_succ (β : ℝ) (j : ℕ) : p β (j + 1) = b β (j + 1) * p β j + pPrev β j := rfl
lemma q_succ (β : ℝ) (j : ℕ) : q β (j + 1) = b β (j + 1) * q β j + qPrev β j := rfl

section IrrationalProps

variable {β : ℝ}

lemma rem_irrational (hβ : Irrational β) : ∀ n : ℕ, Irrational (rem β n)
  | 0 => hβ
  | n + 1 => by
    have ih := rem_irrational hβ n
    have hsub : Irrational (rem β n - (b β n : ℝ)) := by
      rintro ⟨r, hr⟩
      exact ih ⟨r + (b β n : ℚ), by push_cast; linarith⟩
    simpa [rem_succ] using hsub.inv

lemma frac_pos (hβ : Irrational β) (n : ℕ) : 0 < rem β n - (b β n : ℝ) := by
  have hle : (b β n : ℝ) ≤ rem β n := Int.floor_le (rem β n)
  have hne : rem β n ≠ (b β n : ℝ) := (rem_irrational hβ n).ne_int (b β n)
  exact sub_pos.mpr (lt_of_le_of_ne hle hne.symm)

lemma frac_lt_one (β : ℝ) (n : ℕ) : rem β n - (b β n : ℝ) < 1 := by
  have h := Int.lt_floor_add_one (rem β n)
  change rem β n < (b β n : ℝ) + 1 at h
  linarith

lemma rem_succ_gt_one (hβ : Irrational β) (n : ℕ) : 1 < rem β (n + 1) := by
  rw [rem_succ]
  exact one_lt_inv₀ (frac_pos hβ n) |>.mpr (frac_lt_one β n)

lemma tau_gt_one (hβ : Irrational β) (j : ℕ) : 1 < tau β j := rem_succ_gt_one hβ j

lemma tau_pos (hβ : Irrational β) (j : ℕ) : 0 < tau β j := zero_lt_one.trans (tau_gt_one hβ j)

lemma one_le_b_succ (hβ : Irrational β) (j : ℕ) : 1 ≤ b β (j + 1) := by
  unfold b
  exact Int.le_floor.mpr (by exact_mod_cast (tau_gt_one hβ j).le)

lemma b_succ_lt_tau (hβ : Irrational β) (j : ℕ) : (b β (j + 1) : ℝ) < tau β j := by
  have h := frac_pos hβ (j + 1)
  rw [tau_def]
  linarith

lemma tau_lt_b_succ_add_one (β : ℝ) (j : ℕ) : tau β j < (b β (j + 1) : ℝ) + 1 := by
  have h := frac_lt_one β (j + 1)
  rw [tau_def]
  linarith

lemma tau_eq_add_inv (β : ℝ) (j : ℕ) :
    tau β j = (b β (j + 1) : ℝ) + (tau β (j + 1))⁻¹ := by
  change rem β (j + 1) = (b β (j + 1) : ℝ) + ((rem β (j + 1) - (b β (j + 1) : ℝ))⁻¹)⁻¹
  rw [inv_inv]
  ring

lemma beta_eq_b_zero_add_inv_tau (β : ℝ) :
    β = (b β 0 : ℝ) + (tau β 0)⁻¹ := by
  change β = (b β 0 : ℝ) + ((β - (b β 0 : ℝ))⁻¹)⁻¹
  rw [inv_inv]
  ring

/-- Convergent denominator positivity and ordering. -/
lemma qAux_nonneg (hβ : Irrational β) : ∀ n : ℕ, 0 ≤ qAux β n
  | 0 => le_rfl
  | 1 => zero_le_one
  | j + 2 => by
    have h1 := one_le_b_succ hβ j
    have h2 := qAux_nonneg hβ (j + 1)
    have h3 := qAux_nonneg hβ j
    change 0 ≤ b β (j + 1) * qAux β (j + 1) + qAux β j
    nlinarith

lemma q_pos (hβ : Irrational β) : ∀ j : ℕ, 1 ≤ q β j
  | 0 => le_rfl
  | j + 1 => by
    have h1 := one_le_b_succ hβ j
    have h2 := q_pos hβ j
    have h3 := qAux_nonneg hβ j
    rw [q_succ]
    change 1 ≤ b β (j + 1) * q β j + qAux β j
    nlinarith

lemma qPrev_nonneg (hβ : Irrational β) (j : ℕ) : 0 ≤ qPrev β j := qAux_nonneg hβ j

lemma qPrev_pos (hβ : Irrational β) {j : ℕ} (hj : 1 ≤ j) : 1 ≤ qPrev β j := by
  cases j with
  | zero => omega
  | succ k => exact q_pos hβ k

lemma qPrev_le_q (hβ : Irrational β) : ∀ j : ℕ, qPrev β j ≤ q β j
  | 0 => zero_le_one
  | j + 1 => by
    have h1 := one_le_b_succ hβ j
    have h2 := q_pos hβ j
    have h3 := qPrev_nonneg hβ j
    rw [qPrev_succ, q_succ]
    nlinarith

lemma q_mono (hβ : Irrational β) : Monotone (q β) := by
  intro i j hij
  induction hij with
  | refl => exact le_rfl
  | @step k _ ih => exact ih.trans (qPrev_le_q hβ (k + 1))

lemma q_lt_succ (hβ : Irrational β) {j : ℕ} (hj : 1 ≤ j) : q β j < q β (j + 1) := by
  have h1 := one_le_b_succ hβ j
  have h2 := q_pos hβ j
  have h3 := qPrev_pos hβ hj
  rw [q_succ]
  nlinarith

lemma qPrev_lt_q (hβ : Irrational β) {j : ℕ} (hj : 2 ≤ j) : qPrev β j < q β j := by
  cases j with
  | zero => omega
  | succ k => exact q_lt_succ hβ (by omega)

lemma q_strictMono_from_one (hβ : Irrational β) {i j : ℕ} (hi : 1 ≤ i) (hij : i < j) :
    q β i < q β j := by
  induction hij with
  | refl => exact q_lt_succ hβ hi
  | @step k hk ih => exact ih.trans (q_lt_succ hβ (hi.trans (Nat.le_of_succ_le hk)))

lemma nat_le_q (hβ : Irrational β) : ∀ j : ℕ, (j : ℤ) ≤ q β j
  | 0 => zero_le_one
  | 1 => by
    have h := q_pos hβ 1
    exact_mod_cast h
  | j + 2 => by
    have ih := nat_le_q hβ (j + 1)
    have hlt : q β (j + 1) < q β (j + 2) := q_lt_succ hβ (show 1 ≤ j + 1 by omega)
    omega

lemma q_tendsto_atTop (hβ : Irrational β) :
    Tendsto (fun j : ℕ => (q β j : ℝ)) atTop atTop := by
  refine tendsto_atTop_mono (fun j => ?_) tendsto_natCast_atTop_atTop
  exact_mod_cast nat_le_q hβ j

/-- Determinant identity `p_j * q_{j-1} - q_j * p_{j-1} = (-1)^(j+1)`. -/
theorem det_eq (β : ℝ) : ∀ j : ℕ,
    p β j * qPrev β j - q β j * pPrev β j = (-1 : ℤ) ^ (j + 1)
  | 0 => by simp
  | j + 1 => by
    have ih := det_eq β j
    rw [p_succ, q_succ, pPrev_succ, qPrev_succ]
    calc
      (b β (j + 1) * p β j + pPrev β j) * q β j -
          (b β (j + 1) * q β j + qPrev β j) * p β j
        = -(p β j * qPrev β j - q β j * pPrev β j) := by ring
      _ = -((-1 : ℤ) ^ (j + 1)) := by rw [ih]
      _ = (-1 : ℤ) ^ (j + 2) := by rw [pow_succ]; ring

theorem abs_det_eq_one (β : ℝ) (j : ℕ) :
    |p β j * qPrev β j - q β j * pPrev β j| = 1 := by
  rw [det_eq]
  rcases Nat.even_or_odd (j + 1) with ⟨k, hk⟩ | ⟨k, hk⟩
  · rw [hk, ← two_mul, pow_mul, show (-1 : ℤ) ^ 2 = 1 by decide, one_pow]
    rfl
  · rw [hk, pow_add, pow_mul, show (-1 : ℤ) ^ 2 = 1 by decide, one_pow, one_mul, pow_one]
    rfl

lemma denom_pos (hβ : Irrational β) (j : ℕ) :
    0 < (q β j : ℝ) * tau β j + (qPrev β j : ℝ) := by
  have hq : (1 : ℝ) ≤ (q β j : ℝ) := by exact_mod_cast q_pos hβ j
  have hqp : (0 : ℝ) ≤ (qPrev β j : ℝ) := by exact_mod_cast qPrev_nonneg hβ j
  have ht : 1 < tau β j := tau_gt_one hβ j
  nlinarith

/-- Exact representation `β = (p_j * τ_j + p_{j-1}) / (q_j * τ_j + q_{j-1})`. -/
theorem beta_eq_convergent_tau (hβ : Irrational β) : ∀ j : ℕ,
    β = ((p β j : ℝ) * tau β j + (pPrev β j : ℝ)) /
        ((q β j : ℝ) * tau β j + (qPrev β j : ℝ))
  | 0 => by
    have ht : tau β 0 ≠ 0 := (tau_pos hβ 0).ne'
    simp only [p_zero, pPrev_zero, q_zero, qPrev_zero, Int.cast_one, Int.cast_zero,
      one_mul, add_zero]
    conv_lhs => rw [beta_eq_b_zero_add_inv_tau β]
    field_simp
  | j + 1 => by
    have ih := beta_eq_convergent_tau hβ j
    have hrec := tau_eq_add_inv β j
    have ht1 : tau β (j + 1) ≠ 0 := (tau_pos hβ (j + 1)).ne'
    have hd0 : (q β j : ℝ) * tau β j + (qPrev β j : ℝ) ≠ 0 := (denom_pos hβ j).ne'
    have hd1 : (q β (j + 1) : ℝ) * tau β (j + 1) + (qPrev β (j + 1) : ℝ) ≠ 0 :=
      (denom_pos hβ (j + 1)).ne'
    conv_lhs => rw [ih]
    rw [hrec]
    simp only [p_succ, q_succ, pPrev_succ, qPrev_succ, Int.cast_add, Int.cast_mul]
    field_simp
    ring

/-- Signed convergent error `q_j * β - p_j = (-1)^j / (q_j * τ_j + q_{j-1})`. -/
theorem q_mul_beta_sub_p (hβ : Irrational β) (j : ℕ) :
    (q β j : ℝ) * β - (p β j : ℝ) =
      ((-1 : ℝ) ^ j) / ((q β j : ℝ) * tau β j + (qPrev β j : ℝ)) := by
  have hd : (q β j : ℝ) * tau β j + (qPrev β j : ℝ) ≠ 0 := (denom_pos hβ j).ne'
  have hdet : (p β j : ℝ) * (qPrev β j : ℝ) - (q β j : ℝ) * (pPrev β j : ℝ) =
      (-1 : ℝ) ^ (j + 1) := by
    exact_mod_cast det_eq β j
  have hβeq := beta_eq_convergent_tau hβ j
  calc
    (q β j : ℝ) * β - (p β j : ℝ)
      = (q β j : ℝ) * (((p β j : ℝ) * tau β j + (pPrev β j : ℝ)) /
          ((q β j : ℝ) * tau β j + (qPrev β j : ℝ))) - (p β j : ℝ) := by
        rw [← hβeq]
    _ = ((-1 : ℝ) ^ j) / ((q β j : ℝ) * tau β j + (qPrev β j : ℝ)) := by
        field_simp
        rw [pow_succ] at hdet
        linear_combination -hdet

theorem abs_q_mul_beta_sub_p (hβ : Irrational β) (j : ℕ) :
    |(q β j : ℝ) * β - (p β j : ℝ)| =
      1 / ((q β j : ℝ) * tau β j + (qPrev β j : ℝ)) := by
  rw [q_mul_beta_sub_p hβ j, abs_div, abs_pow, abs_neg, abs_one, one_pow,
    abs_of_pos (denom_pos hβ j)]

/-- Relation `q_{j-1} * β - p_{j-1} = - τ_j * (q_j * β - p_j)`. -/
theorem qPrev_mul_beta_sub_pPrev (hβ : Irrational β) (j : ℕ) :
    (qPrev β j : ℝ) * β - (pPrev β j : ℝ) =
      -tau β j * ((q β j : ℝ) * β - (p β j : ℝ)) := by
  have hd : (q β j : ℝ) * tau β j + (qPrev β j : ℝ) ≠ 0 := (denom_pos hβ j).ne'
  have hdet : (p β j : ℝ) * (qPrev β j : ℝ) - (q β j : ℝ) * (pPrev β j : ℝ) =
      (-1 : ℝ) ^ (j + 1) := by
    exact_mod_cast det_eq β j
  have hβeq := beta_eq_convergent_tau hβ j
  rw [q_mul_beta_sub_p hβ j]
  calc
    (qPrev β j : ℝ) * β - (pPrev β j : ℝ)
      = (qPrev β j : ℝ) * (((p β j : ℝ) * tau β j + (pPrev β j : ℝ)) /
          ((q β j : ℝ) * tau β j + (qPrev β j : ℝ))) - (pPrev β j : ℝ) := by
        rw [← hβeq]
    _ = -tau β j * ((-1 : ℝ) ^ j / ((q β j : ℝ) * tau β j + (qPrev β j : ℝ))) := by
        apply mul_right_cancel₀ hd
        rw [sub_mul, mul_assoc, div_mul_cancel₀ _ hd, mul_assoc, div_mul_cancel₀ _ hd]
        rw [pow_succ] at hdet
        linear_combination tau β j * hdet

theorem abs_qPrev_mul_beta_sub_pPrev (hβ : Irrational β) (j : ℕ) :
    |(qPrev β j : ℝ) * β - (pPrev β j : ℝ)| =
      tau β j / ((q β j : ℝ) * tau β j + (qPrev β j : ℝ)) := by
  rw [qPrev_mul_beta_sub_pPrev hβ j, abs_mul, abs_neg, abs_of_pos (tau_pos hβ j),
    abs_q_mul_beta_sub_p hβ j]
  ring

/-- Denominator-cutoff index set `{j : ℕ | q_j ≤ X}`. -/
def cutoffIndices (β : ℝ) (X : ℝ) : Finset ℕ :=
  (Finset.range (Nat.floor X + 1)).filter (fun j => (q β j : ℝ) ≤ X)

lemma mem_cutoffIndices (hβ : Irrational β) {X : ℝ} {j : ℕ} :
    j ∈ cutoffIndices β X ↔ (q β j : ℝ) ≤ X := by
  unfold cutoffIndices
  rw [Finset.mem_filter, Finset.mem_range]
  constructor
  · exact fun h => h.2
  · intro hq
    refine ⟨?_, hq⟩
    have hj : (j : ℝ) ≤ X := (by exact_mod_cast nat_le_q hβ j : (j : ℝ) ≤ q β j).trans hq
    have hX : 0 ≤ X := (Nat.cast_nonneg j).trans hj
    exact Nat.lt_succ_of_le ((Nat.le_floor_iff hX).mpr hj)

lemma cutoffIndices_nonempty (hβ : Irrational β) {X : ℝ} (hX : 1 ≤ X) :
    (cutoffIndices β X).Nonempty := by
  refine ⟨0, (mem_cutoffIndices hβ).mpr ?_⟩
  simpa [q_zero] using hX

/-- Maximum partial quotient `D(X) = max_{j ≥ 0, q_j ≤ X} b_{j+1}`. -/
def D (β : ℝ) (X : ℝ) : ℕ :=
  (cutoffIndices β X).sup (fun j => (b β (j + 1)).toNat)

lemma b_succ_le_D (hβ : Irrational β) {X : ℝ} {j : ℕ} (hq : (q β j : ℝ) ≤ X) :
    b β (j + 1) ≤ (D β X : ℤ) := by
  have hmem : j ∈ cutoffIndices β X := (mem_cutoffIndices hβ).mpr hq
  have hle : (b β (j + 1)).toNat ≤ D β X := Finset.le_sup (f := fun j => (b β (j + 1)).toNat) hmem
  have hpos : 0 ≤ b β (j + 1) := by linarith [one_le_b_succ hβ j]
  have hcast : ((b β (j + 1)).toNat : ℤ) = b β (j + 1) := Int.toNat_of_nonneg hpos
  linarith [show ((b β (j + 1)).toNat : ℤ) ≤ (D β X : ℤ) by exact_mod_cast hle]

lemma exists_max_digit (hβ : Irrational β) {X : ℝ} (hX : 1 ≤ X) :
    ∃ j : ℕ, (q β j : ℝ) ≤ X ∧ b β (j + 1) = (D β X : ℤ) := by
  obtain ⟨j, hj, hsup⟩ := Finset.exists_mem_eq_sup (cutoffIndices β X)
    (cutoffIndices_nonempty hβ hX) (fun j => (b β (j + 1)).toNat)
  have hpos : 0 ≤ b β (j + 1) := by linarith [one_le_b_succ hβ j]
  refine ⟨j, (mem_cutoffIndices hβ).mp hj, ?_⟩
  have hD : D β X = (b β (j + 1)).toNat := hsup
  rw [hD, Int.toNat_of_nonneg hpos]

lemma one_le_D (hβ : Irrational β) {X : ℝ} (hX : 1 ≤ X) : 1 ≤ D β X := by
  have h0 := b_succ_le_D hβ (j := 0) (by simpa [q_zero] using hX)
  have hb := one_le_b_succ hβ 0
  omega

lemma D_mono (hβ : Irrational β) {X Y : ℝ} (hXY : X ≤ Y) : D β X ≤ D β Y := by
  refine Finset.sup_mono ?_
  intro j hj
  exact (mem_cutoffIndices hβ).mpr (((mem_cutoffIndices hβ).mp hj).trans hXY)

/-- Finite-cutoff lattice lower bound (18) from `BoundedQuotients.md` §4:
for every integer `1 ≤ k ≤ X` and every `ℓ : ℤ`, choosing the largest `j` with `q_j ≤ k`,
`|k * β - ℓ| ≥ 1 / (q_j * τ_j + q_{j-1}) ≥ 1 / (k * (D β X + 2))`. -/
theorem cutoff_lattice_lower_with_index (hβ : Irrational β) {X : ℝ} {k : ℤ} (hk1 : 1 ≤ k)
    (hkX : (k : ℝ) ≤ X) (ℓ : ℤ) :
    ∃ j : ℕ, q β j ≤ k ∧ k < q β (j + 1) ∧
      1 / ((q β j : ℝ) * tau β j + (qPrev β j : ℝ)) ≤ |(k : ℝ) * β - (ℓ : ℝ)| ∧
      1 / ((k : ℝ) * ((D β X : ℝ) + 2)) ≤ 1 / ((q β j : ℝ) * tau β j + (qPrev β j : ℝ)) := by
  have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
  let Sk := cutoffIndices β (k : ℝ)
  have hSk : Sk.Nonempty := cutoffIndices_nonempty hβ hkR
  let j := Sk.max' hSk
  have hj_mem : j ∈ Sk := Finset.max'_mem Sk hSk
  have hqj : q β j ≤ k := by exact_mod_cast (mem_cutoffIndices hβ).mp hj_mem
  have hqj1 : k < q β (j + 1) := by
    by_contra hle
    push Not at hle
    have hmem1 : j + 1 ∈ Sk := (mem_cutoffIndices hβ).mpr (by exact_mod_cast hle)
    have hmax : j + 1 ≤ j := Finset.le_max' Sk (j + 1) hmem1
    omega
  refine ⟨j, hqj, hqj1, ?_, ?_⟩
  · -- Lattice basis expansion `(k, ℓ) = m' (q_j, p_j) + n' (q_{j-1}, p_{j-1})`
    let ε : ℤ := (-1 : ℤ) ^ (j + 1)
    have hε2 : ε * ε = 1 := by
      dsimp [ε]
      rw [← mul_pow]
      norm_num
    have hdet : p β j * qPrev β j - q β j * pPrev β j = ε := det_eq β j
    let m' : ℤ := ε * (ℓ * qPrev β j - k * pPrev β j)
    let n' : ℤ := ε * (k * p β j - ℓ * q β j)
    have hk_eq : m' * q β j + n' * qPrev β j = k := by
      dsimp [m', n']
      linear_combination k * ε * hdet + k * hε2
    have hℓ_eq : m' * p β j + n' * pPrev β j = ℓ := by
      dsimp [m', n']
      linear_combination ℓ * ε * hdet + ℓ * hε2
    have hlin : (k : ℝ) * β - (ℓ : ℝ) =
        ((m' : ℝ) - tau β j * (n' : ℝ)) * ((q β j : ℝ) * β - (p β j : ℝ)) := by
      have hkR' : (k : ℝ) = (m' : ℝ) * (q β j : ℝ) + (n' : ℝ) * (qPrev β j : ℝ) := by
        exact_mod_cast hk_eq.symm
      have hℓR' : (ℓ : ℝ) = (m' : ℝ) * (p β j : ℝ) + (n' : ℝ) * (pPrev β j : ℝ) := by
        exact_mod_cast hℓ_eq.symm
      rw [hkR', hℓR']
      linear_combination (n' : ℝ) * qPrev_mul_beta_sub_pPrev hβ j
    have hone_le : (1 : ℝ) ≤ |(m' : ℝ) - tau β j * (n' : ℝ)| := by
      by_contra hlt
      push Not at hlt
      have hbounds := abs_lt.mp hlt
      have hbt : (b β (j + 1) : ℝ) < tau β j := b_succ_lt_tau hβ j
      rcases lt_trichotomy n' 0 with hn_neg | hn_zero | hn_pos
      · -- Case `n' < 0`
        have hn_le : (n' : ℝ) ≤ -1 := by exact_mod_cast (show n' ≤ -1 by omega)
        have hmul : tau β j * (n' : ℝ) < (b β (j + 1) : ℝ) * (n' : ℝ) :=
          mul_lt_mul_of_neg_right hbt (by exact_mod_cast hn_neg)
        have hm_lt : (m' : ℝ) < (b β (j + 1) * n' + 1 : ℤ) := by
          push_cast; linarith [hbounds.2]
        have hm_le : m' ≤ b β (j + 1) * n' := by
          have : m' < b β (j + 1) * n' + 1 := by exact_mod_cast hm_lt
          omega
        have hqp_nn := qPrev_nonneg hβ j
        have hq_pos := q_pos hβ j
        have hq1_pos := q_pos hβ (j + 1)
        have hk_le : k ≤ n' * q β (j + 1) := by
          rw [← hk_eq, q_succ]
          nlinarith
        nlinarith
      · -- Case `n' = 0`
        rw [hn_zero] at hbounds hk_eq
        simp only [Int.cast_zero, mul_zero, sub_zero, zero_mul, add_zero] at hbounds hk_eq
        have hm0 : m' = 0 := by
          have h1 : (-1 : ℤ) < m' := by exact_mod_cast hbounds.1
          have h2 : m' < 1 := by exact_mod_cast hbounds.2
          omega
        rw [hm0, zero_mul] at hk_eq
        omega
      · -- Case `n' > 0`
        have hn_ge : 1 ≤ n' := by omega
        have hmul : (b β (j + 1) : ℝ) * (n' : ℝ) < tau β j * (n' : ℝ) :=
          mul_lt_mul_of_pos_right hbt (by exact_mod_cast hn_pos)
        have hm_gt : ((b β (j + 1) * n' - 1 : ℤ) : ℝ) < (m' : ℝ) := by
          push_cast; linarith [hbounds.1]
        have hm_ge : b β (j + 1) * n' ≤ m' := by
          have : b β (j + 1) * n' - 1 < m' := by exact_mod_cast hm_gt
          omega
        have hqp_nn := qPrev_nonneg hβ j
        have hq_pos := q_pos hβ j
        have hq1_pos := q_pos hβ (j + 1)
        have hk_ge : q β (j + 1) ≤ k := by
          rw [← hk_eq, q_succ]
          nlinarith
        omega
    rw [hlin, abs_mul, abs_q_mul_beta_sub_p hβ j]
    have hpos : 0 < 1 / ((q β j : ℝ) * tau β j + (qPrev β j : ℝ)) :=
      one_div_pos.mpr (denom_pos hβ j)
    calc
      1 / ((q β j : ℝ) * tau β j + (qPrev β j : ℝ))
        = 1 * (1 / ((q β j : ℝ) * tau β j + (qPrev β j : ℝ))) := (one_mul _).symm
      _ ≤ |(m' : ℝ) - tau β j * (n' : ℝ)| *
          (1 / ((q β j : ℝ) * tau β j + (qPrev β j : ℝ))) :=
        mul_le_mul_of_nonneg_right hone_le hpos.le
  · -- Denominator comparison `q_j * τ_j + q_{j-1} ≤ k * (D β X + 2)`
    have hqjX : (q β j : ℝ) ≤ X := (by exact_mod_cast hqj : (q β j : ℝ) ≤ k).trans hkX
    have hbD : (b β (j + 1) : ℝ) ≤ (D β X : ℝ) := by exact_mod_cast b_succ_le_D hβ hqjX
    have htau : tau β j < (D β X : ℝ) + 1 := (tau_lt_b_succ_add_one β j).trans_le (by linarith)
    have hq_pos_R : (0 : ℝ) < (q β j : ℝ) := by exact_mod_cast (show 0 < q β j by linarith [q_pos hβ j])
    have hqp_le : (qPrev β j : ℝ) ≤ (q β j : ℝ) := by exact_mod_cast qPrev_le_q hβ j
    have hqj_le_k : (q β j : ℝ) ≤ (k : ℝ) := by exact_mod_cast hqj
    have hden_le : (q β j : ℝ) * tau β j + (qPrev β j : ℝ) ≤
        (k : ℝ) * ((D β X : ℝ) + 2) := by
      have h1 : (q β j : ℝ) * tau β j ≤ (q β j : ℝ) * ((D β X : ℝ) + 1) :=
        mul_le_mul_of_nonneg_left htau.le hq_pos_R.le
      have h2 : (q β j : ℝ) * ((D β X : ℝ) + 2) ≤ (k : ℝ) * ((D β X : ℝ) + 2) :=
        mul_le_mul_of_nonneg_right hqj_le_k (by positivity)
      linarith
    exact one_div_le_one_div_of_le (denom_pos hβ j) hden_le

/-- Direct form of the finite-cutoff lattice lower bound (18). -/
theorem cutoff_lattice_lower (hβ : Irrational β) {X : ℝ} {k : ℤ} (hk1 : 1 ≤ k)
    (hkX : (k : ℝ) ≤ X) (ℓ : ℤ) :
    1 / ((k : ℝ) * ((D β X : ℝ) + 2)) ≤ |(k : ℝ) * β - (ℓ : ℝ)| := by
  obtain ⟨_, _, _, h1, h2⟩ := cutoff_lattice_lower_with_index hβ hk1 hkX ℓ
  exact h2.trans h1

/-- Sign-agnostic version of (18) for any nonzero `k : ℤ` with `|k| ≤ X`. -/
theorem cutoff_lattice_lower_abs (hβ : Irrational β) {X : ℝ} {k : ℤ} (hk0 : k ≠ 0)
    (hkX : |(k : ℝ)| ≤ X) (ℓ : ℤ) :
    1 / (|(k : ℝ)| * ((D β X : ℝ) + 2)) ≤ |(k : ℝ) * β - (ℓ : ℝ)| := by
  rcases lt_or_gt_of_ne hk0 with hneg | hpos
  · have h1 : 1 ≤ -k := by omega
    have hX : ((-k : ℤ) : ℝ) ≤ X := by
      rw [Int.cast_neg]
      simpa [abs_of_neg (show (k : ℝ) < 0 by exact_mod_cast hneg)] using hkX
    have h := cutoff_lattice_lower hβ h1 hX (-ℓ)
    have h_abs : |((-k : ℤ) : ℝ) * β - ((-ℓ : ℤ) : ℝ)| = |(k : ℝ) * β - (ℓ : ℝ)| := by
      push_cast
      rw [show -(k : ℝ) * β - -(ℓ : ℝ) = -((k : ℝ) * β - (ℓ : ℝ)) by ring, abs_neg]
    have h_k : ((-k : ℤ) : ℝ) = |(k : ℝ)| := by
      rw [Int.cast_neg, abs_of_neg (show (k : ℝ) < 0 by exact_mod_cast hneg)]
    rwa [h_abs, h_k] at h
  · have h1 : 1 ≤ k := by omega
    have hX : (k : ℝ) ≤ X := by
      simpa [abs_of_pos (show (0 : ℝ) < k by exact_mod_cast hpos)] using hkX
    have h := cutoff_lattice_lower hβ h1 hX ℓ
    rwa [abs_of_pos (show (0 : ℝ) < k by exact_mod_cast hpos)]

/-- Boundedness of partial quotients `b_{j+1}` is equivalent to boundedness of `D β X`. -/
theorem bddAbove_digits_iff_D_bdd (hβ : Irrational β) :
    BddAbove (Set.range (fun j : ℕ => b β (j + 1))) ↔
      ∃ M : ℝ, ∀ X : ℝ, 1 ≤ X → (D β X : ℝ) ≤ M := by
  constructor
  · rintro ⟨B, hB⟩
    refine ⟨max (B : ℝ) 1, fun X hX => ?_⟩
    obtain ⟨j, _, hj⟩ := exists_max_digit hβ hX
    have hle : b β (j + 1) ≤ B := hB ⟨j, rfl⟩
    have hDR : (D β X : ℝ) ≤ (B : ℝ) := by
      have : (D β X : ℤ) ≤ B := by linarith
      exact_mod_cast this
    exact hDR.trans (le_max_left _ _)
  · rintro ⟨M, hM⟩
    refine ⟨⌈M⌉, ?_⟩
    rintro _ ⟨j, rfl⟩
    have h1 : (1 : ℝ) ≤ (q β j : ℝ) := by exact_mod_cast q_pos hβ j
    have hDj : (b β (j + 1) : ℝ) ≤ (D β (q β j : ℝ) : ℝ) := by
      exact_mod_cast b_succ_le_D hβ (X := (q β j : ℝ)) le_rfl
    have hle : (b β (j + 1) : ℝ) ≤ (⌈M⌉ : ℝ) :=
      hDj.trans ((hM _ h1).trans (Int.le_ceil M))
    exact_mod_cast hle

end IrrationalProps

#print axioms rem_irrational
#print axioms det_eq
#print axioms beta_eq_convergent_tau
#print axioms q_mul_beta_sub_p
#print axioms qPrev_mul_beta_sub_pPrev
#print axioms cutoff_lattice_lower_with_index
#print axioms cutoff_lattice_lower
#print axioms cutoff_lattice_lower_abs
#print axioms bddAbove_digits_iff_D_bdd

end NeonCF
