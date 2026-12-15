import LocalChord
import LocalGauss
import LocalDiscr

/-! At any ultrametric place the entire off-diagonal chordal
energy is paid by the discriminant, without a leading-coefficient
error. A single diagonal correction suffices for each local maximum. -/
noncomputable section
open Real LocalChord TraceRoots TraceNormalize
open scoped Classical
namespace LocalEnergy

variable {K : Type*} [NormedField K]

def cost (S : Finset K) := ∑ z ∈ S, ∑ w ∈ S, kernel z w
def mass (S : Finset K) (a : Option K) := ∑ z ∈ S, weight z a

lemma expand (z w : K) :
    kernel z w = log (m z) + log (m w) - log ‖z-w‖ -
      (if z = w then 2 * log (m z) else 0) := by
  by_cases h : z = w
  · subst w
    simp [kernel]
    ring
  simp [kernel,h]

lemma identity (S : Finset K) :
    cost S = (2*(S.card:ℝ)-2) * (∑ z ∈ S, log (m z)) -
      ∑ z ∈ S, ∑ w ∈ S, log ‖z-w‖ := by
  unfold cost
  simp only [expand,Finset.sum_sub_distrib,Finset.sum_add_distrib,
    Finset.sum_const,nsmul_eq_mul,Finset.sum_ite_eq,← Finset.mul_sum]
  rw [Finset.sum_congr rfl (fun z hz => if_pos hz :
    ∀ z ∈ S, (if z ∈ S then 2*log (m z) else 0) = 2*log (m z)),← Finset.mul_sum]
  ring

theorem exact_cost (K : Type*) [NormedField K] [CharZero K] [IsUltrametricDist K]
    [IsAlgClosed K] {R : P} (hR : Factor R) :
    cost (R.aroots K).toFinset = -log ‖(R.discr:K)‖ := by
  rw [identity,LocalDiscr.card K hR,LocalDiscr.log_discr K hR]
  have he : (∑ z ∈ (R.aroots K).toFinset, log (m z)) = -log ‖(R.leadingCoeff:K)‖ :=
    eq_neg_of_add_eq_zero_right (LocalGauss.gauss K hR)
  rw [he]
  ring

variable [IsUltrametricDist K]

lemma nn (S : Finset K) : 0 ≤ cost S := Finset.sum_nonneg fun _ _ =>
  Finset.sum_nonneg fun _ _ => kernel_nonneg _ _

theorem square (S : Finset K) (a : Option K) :
    mass S a * (mass S a - 1) ≤ cost S := by
  have h (z w : K) : weight z a * weight w a ≤
      kernel z w + (if z = w then weight z a else 0) := by
    by_cases e : z = w
    · subst w
      rw [if_pos rfl]
      exact (mul_le_of_le_one_left (weight_nn _ _) (weight_le _ _)).trans
        (le_add_of_nonneg_left (kernel_nonneg _ _))
    rw [if_neg e,add_zero]
    exact product e a
  have hh := Finset.sum_le_sum (s:=S) fun z _ => Finset.sum_le_sum (s:=S) fun w _ => h z w
  simp only [Finset.sum_add_distrib,Finset.sum_ite_eq,← Finset.mul_sum,← Finset.sum_mul] at hh
  rw [Finset.sum_congr rfl (fun z hz => if_pos hz :
    ∀ z ∈ S, (if z ∈ S then weight z a else 0) = weight z a)] at hh
  unfold mass cost
  linarith

theorem excess (S : Finset K) (a : Option K) :
    (max 0 (mass S a - 1)) ^ 2 ≤ cost S := by
  rcases le_total (mass S a) 1 with h|h
  · rw [max_eq_left (sub_nonpos.mpr h), zero_pow (by decide : 2 ≠ 0)]
    exact nn S
  rw [max_eq_right (sub_nonneg.mpr h)]
  nlinarith [square S a]

theorem upper (S : Finset K) (a : Option K) : mass S a ≤ 1 + sqrt (cost S) := by
  have he := sqrt_le_sqrt (excess S a)
  rw [sqrt_sq (le_max_left _ _)] at he
  linarith [le_max_right 0 (mass S a - 1)]

#print axioms exact_cost
#print axioms square
#print axioms excess
#print axioms upper
end LocalEnergy
