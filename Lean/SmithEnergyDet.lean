import SmithEnergyBox
import TraceConsequences

/-!
Weighted determinant lower bound for arithmetic probabilities.  The
integer polynomial produced by the box argument cannot be small on
the whole support once the external field is centered at its mean.
-/
noncomputable section
open MeasureTheory Real Matrix TraceConsequences
open scoped Classical
namespace SmithEnergy

variable {n : ℕ} {μ : Measure ℝ} {S : Set ℝ}

def ipoly (z : Fin n → ℤ) : Polynomial ℤ :=
  ∑ i, Polynomial.C (z i) * Polynomial.X ^ (i : ℕ)

lemma ipoly_ne {z : Fin n → ℤ} (hz : z ≠ 0) : ipoly z ≠ 0 := by
  intro h
  apply hz
  ext i
  have hi := congrArg (fun p : Polynomial ℤ => p.coeff (i:ℕ)) h
  simpa [ipoly,Polynomial.finsetSum_coeff,Polynomial.coeff_C_mul_X_pow,Fin.val_inj] using hi

def row (n : ℕ) (q : ℝ → ℝ) (x : ℝ) (i : Fin n) :=
  exp (-(n:ℝ) * q x) * x^(i:ℕ)

def weighted (q : ℝ → ℝ) (u : Fin n → ℝ) := Matrix.of (fun i => row n q (u i))

lemma ipoly_eq (z : Fin n → ℤ) (q : ℝ → ℝ) (x : ℝ) :
    |(fun j => (z j : ℝ)) ⬝ᵥ row n q x| =
      exp (-(n:ℝ) * q x) * ‖Polynomial.aeval (x : ℂ) (ipoly z)‖ := by
  have he : Polynomial.aeval (x : ℂ) (ipoly z) =
      ((∑ j, (z j : ℝ)*x^(j:ℕ) : ℝ) : ℂ) := by
    simp [ipoly]
  rw [he,Complex.norm_real,Real.norm_eq_abs,← abs_of_pos (exp_pos _),← abs_mul]
  congr 1
  rw [dotProduct,Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by unfold row; ring

lemma det_formula (q : ℝ → ℝ) (u : Fin n → ℝ) :
    (weighted q u).det = (∏ i, exp (-(n:ℝ) * q (u i))) * (vandermonde u).det :=
  Matrix.det_mul_column (fun i => exp (-(n:ℝ) * q (u i))) (vandermonde u)

lemma det_nonzero (q : ℝ → ℝ) (u : Fin n → ℝ) :
    (weighted q u).det ≠ 0 ↔ Function.Injective u := by
  rw [det_formula,mul_ne_zero_iff,Matrix.det_vandermonde_ne_zero_iff]
  exact and_iff_right (Finset.prod_ne_zero_iff.mpr (fun _ _ => (exp_pos _).ne'))

lemma max_tuple (n : ℕ) (q : ℝ → ℝ) (hq : Continuous q) (hk : IsCompact S)
    (hS : Set.Icc (0:ℝ) 1 ⊆ S) (hn : 0 < n) :
    ∃ u : Fin n → ℝ, (∀ i, u i ∈ S) ∧ (weighted q u).det ≠ 0 ∧
    ∀ x ∈ S, ∀ i, |((weighted q u).updateRow i (row n q x)).det| ≤ |(weighted q u).det| := by
  let T := Set.univ.pi (fun _ : Fin n => S)
  have ht : IsCompact T := isCompact_univ_pi (fun _ => hk)
  let v := fun i : Fin n => (i.val : ℝ) / n
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hv : v ∈ T := by
    intro i _
    exact hS ⟨by unfold v; positivity, (div_le_one hn').mpr (by exact_mod_cast i.isLt.le)⟩
  have hinj : Function.Injective v := by
    intro i j hij
    have he := (div_left_inj' hn'.ne').mp hij
    exact Fin.ext (by exact_mod_cast he)
  have hcont : Continuous (fun u : Fin n → ℝ => weighted q u) := by
    unfold weighted row
    fun_prop
  obtain ⟨u,hu,hm⟩ := ht.exists_isMaxOn ⟨v,hv⟩ hcont.matrix_det.abs.continuousOn
  have hpos := (abs_pos.mpr ((det_nonzero q v).mpr hinj)).trans_le (hm hv)
  refine ⟨u,fun i => hu i (Set.mem_univ _),abs_pos.mp hpos,?_⟩
  intro x hx i
  have hu' : Function.update u i x ∈ T := by
    intro j _
    by_cases hji : j = i
    · simpa [hji] using hx
    simpa [hji] using hu j (Set.mem_univ _)
  have he : (weighted q u).updateRow i (row n q x) = weighted q (Function.update u i x) := by
    ext j k
    by_cases hji : j = i <;> simp [hji,weighted,Matrix.updateRow_apply]
  rw [he]
  exact hm hu'

theorem det_lower (hm : admissible μ) (hn : 0 < n)
    (q : ℝ → ℝ) (hq : Continuous q) (hi : Integrable q μ) (hz : (∫ x, q x ∂μ) = 0)
    (hk : IsCompact S) (hS : Set.Icc (0:ℝ) 1 ⊆ S) (hs : μ.support ⊆ S) :
    ∃ u : Fin n → ℝ, (∀ i, u i ∈ S) ∧ Function.Injective u ∧
      -((n:ℝ)*log (2*n)) ≤ log |(weighted q u).det| := by
  have := hm.1
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  obtain ⟨u,hu,hne,hmax⟩ := max_tuple n q hq hk hS hn
  refine ⟨u,hu,(det_nonzero q u).mp hne,?_⟩
  let r := (2*(n:ℝ))⁻¹
  have hr : 0 < r := by unfold r; positivity
  have hbound : r^n ≤ |(weighted q u).det| := by
    by_contra! h
    obtain ⟨z,hz',hvec⟩ := box _ hne hr h
    have hp := ipoly_ne hz'
    have hh : (fun x : ℝ => log ‖Polynomial.aeval (x:ℂ) (ipoly z)‖) ≤ᵐ[μ]
        (fun x => (n:ℝ) * q x + log (1/2)) := by
      filter_upwards [Measure.support_mem_ae (μ := μ),hm.2.2 _ hp] with x hx hroot
      have hx' := replacement _ _ _ hne (hmax x (hs hx)) hr.le hvec
      rw [ipoly_eq,show (n:ℝ)*r=1/2 by unfold r; field_simp] at hx'
      have hp' := norm_pos_iff.mpr hroot
      have hl := log_le_log (mul_pos (exp_pos _) hp') hx'
      rw [log_mul (exp_pos _).ne' hp'.ne',log_exp] at hl
      linarith
    have hle := (hm.2.1.lower _ hp).trans (integral_mono_ae (hm.2.1.finite _ hp)
      ((hi.const_mul (n:ℝ)).add (integrable_const _)) hh)
    simp only [Pi.add_apply] at hle
    rw [integral_add (hi.const_mul (n:ℝ)) (integrable_const _),integral_const_mul,
      hz,integral_const,probReal_univ,one_smul] at hle
    linarith [Real.log_neg (show (0:ℝ)<1/2 by norm_num) (by norm_num)]
  have hlog := log_le_log (pow_pos hr n) hbound
  rw [log_pow,show log r = -log (2*n) by unfold r; rw [log_inv]] at hlog
  linarith

#print axioms max_tuple
#print axioms det_lower
end SmithEnergy
