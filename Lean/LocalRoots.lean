import TraceNormalize

/-! Simplicity and cardinality of a normalized orbit in characteristic zero. -/
noncomputable section
open Polynomial TraceRoots TraceNormalize
open scoped Classical
namespace LocalDiscr

variable (K : Type*) [NormedField K] [CharZero K] {R : P}

theorem simple (hR : Factor R) : (R.aroots K).Nodup := by
  rw [aroots_def,IsScalarTower.algebraMap_eq ℤ ℚ K,← map_map]
  exact nodup_roots hR.rational.separable.map

theorem card [IsAlgClosed K] (hR : Factor R) :
    (R.aroots K).toFinset.card = R.natDegree := by
  rw [Multiset.toFinset_card_of_nodup (simple K hR),aroots_def,
    ← (IsAlgClosed.splits _).natDegree_eq_card_roots,
    natDegree_map_eq_of_injective (FaithfulSMul.algebraMap_injective ℤ K)]

#print axioms simple
#print axioms card
end LocalDiscr
