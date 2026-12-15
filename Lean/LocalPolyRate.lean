import LocalProfile
import LocalEnergy

/-!
Quantitative polynomial tests at an ultrametric place. Each root,
counted with its multiplicity, contributes at most one diagonal term
plus the square root of the off-diagonal energy.
-/
noncomputable section
open Polynomial Real LocalChord LocalProfile LocalEnergy
namespace LocalPolyRate

variable {K : Type*} [NormedField K] [IsUltrametricDist K]

lemma deficit (z : K) (s : Multiset K) :
    0 ≤ 1 - (s.map (fun a => chord z (some a))).prod ∧
    1 - (s.map (fun a => chord z (some a))).prod ≤
      (s.map (fun a => weight z (some a))).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.map_cons,Multiset.prod_cons,Multiset.sum_cons]
    have ht := mul_nonneg (nonneg z (some a)) ih.1
    have hu := mul_le_of_le_one_left ih.1 (LocalChord.le z (some a))
    rw [show weight z (some a) = 1 - chord z (some a) from rfl]
    exact ⟨by linarith [LocalChord.le z (some a)],by linarith [ih.2]⟩

lemma weight_sum (S : Finset K) (s : Multiset K) :
    ∑ z ∈ S, (s.map (fun a => weight z (some a))).sum ≤
      (s.card:ℝ) * (1 + sqrt (cost S)) := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.map_cons,Multiset.sum_cons,Finset.sum_add_distrib,
      Multiset.card_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    rw [add_comm ((s.card:ℝ) * _)]
    exact add_le_add (upper S (some a)) ih

variable [IsAlgClosed K]

theorem point (z : K) (P : Polynomial K) :
    0 ≤ P.supNorm - profile z P ∧ P.supNorm - profile z P ≤
      P.supNorm * (P.roots.map (fun a => weight z (some a))).sum := by
  rw [← at_chord,extend,← mul_one_sub]
  have h := deficit z P.roots
  exact ⟨mul_nonneg P.supNorm_nonneg h.1,mul_le_mul_of_nonneg_left h.2 P.supNorm_nonneg⟩

theorem total (S : Finset K) (P : Polynomial K) :
    ∑ z ∈ S, (P.supNorm - profile z P) ≤
      P.supNorm * P.natDegree * (1 + sqrt (cost S)) := by
  apply (Finset.sum_le_sum (s:=S) fun z _ => (point z P).2).trans
  rw [← Finset.mul_sum,(IsAlgClosed.splits P).natDegree_eq_card_roots,mul_assoc]
  exact mul_le_mul_of_nonneg_left (weight_sum S P.roots) P.supNorm_nonneg

theorem average (S : Finset K) (P : Polynomial K) :
    (∑ z ∈ S, (P.supNorm - profile z P)) / S.card ≤
      P.supNorm * P.natDegree * ((1 + sqrt (cost S)) / S.card) := by
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right (total S P) (Nat.cast_nonneg _)

theorem average_eval {S : Finset K} (hS : S.Nonempty) (P : Polynomial K) :
    0 ≤ P.supNorm - (∑ z ∈ S, profile z P) / S.card ∧
      P.supNorm - (∑ z ∈ S, profile z P) / S.card ≤
      P.supNorm * P.natDegree * ((1 + sqrt (cost S)) / S.card) := by
  have hd : (S.card:ℝ) ≠ 0 := by exact_mod_cast (Finset.card_pos.mpr hS).ne'
  have he : (∑ z ∈ S, (P.supNorm - profile z P)) / S.card =
      P.supNorm - (∑ z ∈ S, profile z P) / S.card := by
    rw [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,sub_div,mul_div_cancel_left₀ _ hd]
  rw [← he]
  exact ⟨div_nonneg (Finset.sum_nonneg fun z _ => (point z P).1) (Nat.cast_nonneg _),
    average S P⟩

#print axioms LocalPolyRate.point
#print axioms LocalPolyRate.total
#print axioms LocalPolyRate.average
#print axioms LocalPolyRate.average_eval
end LocalPolyRate

