import TraceNormalize

/-!
A single nonconstant integer polynomial produces an irreducible block of
degree mass exactly one.  We retain the additive constant in the intermediate
decomposition, since dropping the content is a one-sided operation.
-/

noncomputable section
open Polynomial Real TraceRoots TraceMajorant TraceBridge TraceNormalize
open scoped Classical
namespace ChebBlock

variable {p q : P} {a : ℝ}

lemma mass_extend (B : Block) {S : Finset P} (hs : B.s ⊆ S) :
    mass B.s B.w = ∑ p ∈ S, B.w p * p.natDegree := by
  apply Finset.sum_subset hs
  intro p _ hp
  rw [B.outside _ hp,zero_mul]

lemma mass_merge (A B : Block) :
    mass (A.merge B).s (A.merge B).w = mass A.s A.w + mass B.s B.w := by
  rw [mass_extend A (Finset.subset_union_left (s₂:=B.s)),
    mass_extend B (Finset.subset_union_right (s₁:=A.s))]
  simp only [mass,Block.merge,add_mul,Finset.sum_add_distrib]

def Weighted (p : P) (a : ℝ) : Prop :=
  ∃ (B : Block) (c : ℝ), mass B.s B.w = a * p.natDegree ∧ 0 ≤ c ∧ ∀ z : ℂ,
    (regular B.s z ↔ aeval z p ≠ 0) ∧
    (regular B.s z → B.value z + c = a * log ‖aeval z p‖)

lemma constant_case (h : p ≠ 0) (hd : p.natDegree = 0) (ha : 0 < a) :
    Weighted p a := by
  refine ⟨Block.empty,a * logLead p,by simp [Block.empty,mass,hd],
    mul_nonneg ha.le (TraceArcsine.lead_nonneg h),fun z => ?_⟩
  have he : aeval z p = (p.leadingCoeff : ℂ) := by
    conv_lhs => rw [eq_C_of_natDegree_eq_zero hd,aeval_C]
    rw [leadingCoeff,hd]
    rfl
  rw [he]
  simp [Block.empty,regular,Block.value,lc_ne h,logLead]

lemma factor_case (hp : Factor p) (ha : 0 < a) : Weighted p a := by
  refine ⟨Block.atom hp ha,0,by simp [Block.atom,mass],le_rfl,fun z => ?_⟩
  simp [Block.atom,regular,Block.value]

lemma irred_case (hp : Irreducible p) (ha : 0 < a) : Weighted p a := by
  rcases Nat.eq_zero_or_pos p.natDegree with hd | hd
  · exact constant_case hp.ne_zero hd ha
  rcases lt_or_gt_of_ne (leadingCoeff_ne_zero.mpr hp.ne_zero) with hl | hl
  · have hn : Factor (-p) :=
      ⟨(Associated.neg_right_iff.mpr (Associated.refl p)).irreducible hp,
       by rwa [natDegree_neg],by rwa [leadingCoeff_neg,neg_pos]⟩
    simpa [Weighted] using factor_case hn ha
  exact factor_case ⟨hp,hd,hl⟩ ha

lemma Weighted.mul (hp : Weighted p a) (hq : Weighted q a) (hp' : p ≠ 0) (hq' : q ≠ 0) :
    Weighted (p*q) a := by
  obtain ⟨A,c,hAm,hc,hA⟩ := hp
  obtain ⟨B,d,hBm,hd,hB⟩ := hq
  refine ⟨A.merge B,c+d,?_,add_nonneg hc hd,fun z => ?_⟩
  · rw [mass_merge,hAm,hBm,natDegree_mul hp' hq',Nat.cast_add,mul_add]
  rw [Block.regular_merge,map_mul]
  constructor
  · rw [(hA z).1,(hB z).1,mul_ne_zero_iff]
  rintro ⟨h₁,h₂⟩
  rw [Block.value_merge,norm_mul,log_mul (norm_ne_zero_iff.mpr ((hA z).1.mp h₁))
    (norm_ne_zero_iff.mpr ((hB z).1.mp h₂)),mul_add,← (hA z).2 h₁,← (hB z).2 h₂]
  ring

theorem decompose (hp : p ≠ 0) (ha : 0 < a) : Weighted p a := by
  induction p using WfDvdMonoid.induction_on_irreducible with
  | zero => exact False.elim (hp rfl)
  | unit u hu => exact constant_case hp (natDegree_eq_zero_of_isUnit hu) ha
  | mul q r hq hr ih => exact (irred_case hr ha).mul (ih hq) hr.ne_zero hq

theorem normalized (hp : p ≠ 0) (hd : 0 < p.natDegree) :
    ∃ B : Block, mass B.s B.w = 1 ∧ ∀ z : ℂ, regular B.s z →
      aeval z p ≠ 0 ∧ B.value z ≤ log ‖aeval z p‖ / p.natDegree := by
  have h : (0:ℝ) < p.natDegree := by exact_mod_cast hd
  obtain ⟨B,c,hm,hc,hB⟩ := decompose hp (inv_pos.mpr h)
  refine ⟨B,hm.trans (inv_mul_cancel₀ h.ne'),fun z hz => ⟨(hB z).1.mp hz,?_⟩⟩
  rw [div_eq_inv_mul,← (hB z).2 hz]
  exact le_add_of_nonneg_right hc

#print axioms decompose
#print axioms normalized

end ChebBlock
