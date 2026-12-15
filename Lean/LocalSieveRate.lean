import LocalSieve
import LocalWindow

/-! Simultaneous rates at the chosen finite places and at infinity.
The same field works for both degree windows. -/
noncomputable section
open Real TraceRoots TraceNormalize ChebUnit SweepLimit RadialRefund LocalSieve
open scoped Classical
namespace LocalSieveRate

variable {S : Finset Nat.Primes} {D : ℕ} {R : P} {C : ℝ} {F : ℂ → ℂ}

def mass (S : Finset Nat.Primes) (D : ℕ) (R : P) := charge S D R + defects R

theorem cost (S : Finset Nat.Primes) (hD : 0 < D) :
    ∃ (a A : ℝ) (k d₀ : ℕ) (c C : ℝ), a ∈ I ∧ 0 < A ∧ 0 < c ∧ 0 ≤ C ∧
    ∀ R : P, Factor R → d₀ < R.natDegree → c * mass S D R ≤ R.natDegree *
      (score (LocalBump.bump a A k) R - value (LocalBump.bump a A k)) + error C R := by
  obtain ⟨a,A,k,d₀,c,b,C,ha,hA,hc,hb,hC,h⟩ := prescribe S hD
  refine ⟨a,A,k,d₀,min c b,C,ha,hA,lt_min hc hb,hC,?_⟩
  intro R hR hd
  rw [mass,mul_add]
  exact (add_le_add (mul_le_mul_of_nonneg_right (min_le_left _ _) (charge_nn _ _ _))
    (mul_le_mul_of_nonneg_right (min_le_right _ _) (defects_nn _))).trans (h R hR hd)

lemma narrow (hR : Factor R) (hC : 0 ≤ C) {b : ℝ} (hb : 0 < b)
    (h : b * (7+2*C) ≤ R.natDegree * (score F R - value F) + error C R)
    (he : score F R ≤ value F + b / R.natDegree) :
    rebate R ≤ (2*log (R.natDegree:ℝ) - 2*log b) / R.natDegree := by
  have hs := (le_div_iff₀ (ChebOrbit.pos hR)).mp (sub_le_iff_le_add'.mpr he)
  have hu := h.trans (add_le_add le_rfl (min_le_right _ _))
  apply LocalWindow.invert hR hb
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 6 + 2*C)
  linarith

theorem rates (S : Finset Nat.Primes) (hD : 0 < D) :
    ∃ (a A : ℝ) (k d₀ : ℕ) (L b : ℝ), a ∈ I ∧ 0 < A ∧ 0 < L ∧ 0 < b ∧
    ∀ R : P, Factor R → d₀ < R.natDegree →
    let F := LocalBump.bump a A k
    (score F R ≤ value F + log ((R.natDegree:ℝ)+2) / R.natDegree →
      mass S D R ≤ L * log ((R.natDegree:ℝ)+2)) ∧
    (score F R ≤ value F + b / R.natDegree →
      (∃ p ∈ S, 0 < count R p D) →
      rebate R ≤ (2*log (R.natDegree:ℝ) - 2*log b) / R.natDegree) := by
  obtain ⟨a,A,k,d₀,c,C,ha,hA,hc,hC,h⟩ := cost S hD
  have h₂ := log_pos (show (1:ℝ) < 2 by norm_num)
  let b := c * (log 2 / D) / (7+2*C)
  have hb : 0 < b := by unfold b; positivity
  refine ⟨a,A,k,d₀,(3+(2+2*C)/log 2)/c,b,ha,hA,by positivity,hb,?_⟩
  intro R hR hd F
  have hh : c * mass S D R ≤ R.natDegree * (score F R - value F) + error C R := h R hR hd
  constructor
  · intro he
    have hv := (le_div_iff₀ (ChebOrbit.pos hR)).mp (sub_le_iff_le_add'.mpr he)
    have hl : log 2 ≤ log ((R.natDegree:ℝ)+2) :=
      log_le_log (by norm_num) (by linarith [ChebOrbit.pos hR])
    have hx := mul_le_mul_of_nonneg_left hl (show 0 ≤ (2+2*C)/log 2 by positivity)
    rw [div_mul_cancel₀ _ h₂.ne'] at hx
    rw [div_mul_eq_mul_div,le_div_iff₀ hc]
    linarith [hh.trans (add_le_add le_rfl (min_le_left _ _))]
  rintro he ⟨p,hp,hk⟩
  refine narrow hR hC hb (le_trans ?_ hh) he
  unfold b
  rw [div_mul_cancel₀ _ (by positivity : 7+2*C ≠ 0)]
  apply mul_le_mul_of_nonneg_left _ hc.le
  apply le_trans _ (le_add_of_nonneg_right (defects_nn R) : charge S D R ≤ _)
  have hl : log 2 ≤ log (p.val:ℝ) := log_le_log (by norm_num) (by exact_mod_cast p.property.two_le)
  have ht : 1 ≤ (count R p D:ℝ) := by exact_mod_cast hk
  apply le_trans (div_le_div_of_nonneg_right hl (Nat.cast_nonneg D))
  apply le_trans (le_mul_of_one_le_left (div_nonneg (LocalLayers.log_nonneg p)
    (Nat.cast_nonneg D)) ht)
  exact Finset.single_le_sum (f:=fun q => (count R q D:ℝ) * (log (q.val:ℝ)/D))
    (fun q _ => mul_nonneg (Nat.cast_nonneg _) (div_nonneg
      (LocalLayers.log_nonneg q) (Nat.cast_nonneg D))) hp

#print axioms cost
#print axioms narrow
#print axioms rates
end LocalSieveRate
