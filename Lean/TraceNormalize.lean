import TraceConsequences
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.FieldTheory.Separable

/-!
Normalize the finite inequalities in Smith's Theorem 5.11, equation (5.15).

The raw input is an indexed list, allowing repeated, reducible, nonprimitive,
nonmonic and constant polynomials. Its inequality is needed only away from
the listed roots. Every decomposition below preserves that exceptional set.
Integer constants yield a nonnegative additive term. Merging two blocks
adds coefficients even when the two blocks share irreducible factors.
-/

noncomputable section
open Polynomial Real TraceRoots TraceMajorant TraceArcsine TraceExceptions TraceBridge
open scoped Classical
namespace TraceNormalize

variable {p q : P}

/-- Canonical nonconstant factors over the integers. -/
structure Factor (p : P) : Prop where
  irred : Irreducible p
  degree : 0 < p.natDegree
  lead : 0 < p.leadingCoeff

lemma Factor.rational (h : Factor p) : Irreducible (p.map (algebraMap ℤ ℚ)) :=
  (IsPrimitive.Int.irreducible_iff_irreducible_map_cast
    (h.irred.isPrimitive h.degree.ne')).mp h.irred

lemma Factor.simple (h : Factor p) : (p.aroots ℂ).Nodup := by
  rw [aroots_def,IsScalarTower.algebraMap_eq ℤ ℚ ℂ,← map_map]
  exact nodup_roots h.rational.separable.map

lemma Factor.eq_of_dvd (hp : Factor p) (hq : Factor q) (hd : p ∣ q) : p = q := by
  obtain ⟨u,hu⟩ := hp.irred.associated_of_dvd hq.irred hd
  obtain ⟨n,hn,he⟩ := Polynomial.isUnit_iff.mp u.isUnit
  rw [← he] at hu
  rcases Int.isUnit_iff.mp hn with rfl | rfl
  · simpa using hu
  simp only [map_neg,map_one,mul_neg,mul_one] at hu
  have hz := hq.lead
  rw [← hu,leadingCoeff_neg] at hz
  exact False.elim (not_lt_of_ge (neg_nonpos.mpr hp.lead.le) hz)

lemma Factor.divides (hp : Factor p) {z : ℂ} (he : aeval z p = 0)
    (hq : aeval z q = 0) : p ∣ q := by
  have he' : aeval z (p.map (algebraMap ℤ ℚ)) = 0 := by
    rwa [aeval_map_algebraMap]
  have hq' : aeval z (q.map (algebraMap ℤ ℚ)) = 0 := by
    rwa [aeval_map_algebraMap]
  have ha : IsAlgebraic ℚ z := ⟨_,hp.rational.ne_zero,he'⟩
  have hm := (minpoly.irreducible ha.isIntegral).associated_of_dvd hp.rational
    (minpoly.dvd ℚ z he')
  exact (IsPrimitive.Int.dvd_iff_map_cast_dvd_map_cast p q
    (hp.irred.isPrimitive hp.degree.ne')).mpr (hm.dvd'.trans (minpoly.dvd ℚ z hq'))

lemma Factor.disjoint (hp : Factor p) (hq : Factor q) (hne : p ≠ q) :
    Disjoint (rootsOf p) (rootsOf q) := by
  refine Finset.disjoint_left.mpr fun z hz hw => hne (hp.eq_of_dvd hq ?_)
  exact hp.divides (z:=z)
    (mem_aroots.mp (by simpa [rootsOf] using hz : z ∈ p.aroots ℂ)).2
    (mem_aroots.mp (by simpa [rootsOf] using hw : z ∈ q.aroots ℂ)).2

lemma Factor.target (h : Target p) : Factor p :=
  ⟨h.irred,h.pos,by rw [h.monic.leadingCoeff]; exact one_pos⟩

/-- An indexed finite dual inequality on a specified subset of the line. -/
def Raw {ι : Type*} (s : Finset ι) (Q : ι → P) (w : ι → ℝ) (D : Set ℝ) (b : ℝ) : Prop :=
  (∀ i ∈ s, Q i ≠ 0) ∧ (∀ i ∈ s, 0 < w i) ∧
    ∀ x ∈ D, (∀ i ∈ s, aeval (x:ℂ) (Q i) ≠ 0) →
      b + ∑ i ∈ s, w i * log ‖aeval (x:ℂ) (Q i)‖ ≤ x

def SmithDual (b : ℝ) : Prop :=
  ∃ (n : ℕ) (Q : Fin n → P) (w : Fin n → ℝ), Raw Finset.univ Q w (Set.Ici 0) b

def SmithSup (L : ℝ) : Prop := IsLUB {b | SmithDual b} L

structure Block where
  s : Finset P
  w : P → ℝ
  factor : ∀ p ∈ s, Factor p
  pos : ∀ p ∈ s, 0 < w p
  outside : ∀ p ∉ s, w p = 0

namespace Block

def value (B : Block) (z : ℂ) := ∑ p ∈ B.s, B.w p * log ‖aeval z p‖

def empty : Block where
  s := ∅
  w := fun _ => 0
  factor := by simp
  pos := by simp
  outside := by simp

def atom (hp : Factor p) {a : ℝ} (ha : 0 < a) : Block where
  s := {p}
  w := fun q => if q = p then a else 0
  factor := by simpa using hp
  pos := by simpa using ha
  outside := by simp_all

lemma nonneg (B : Block) (p : P) : 0 ≤ B.w p := by
  by_cases h : p ∈ B.s
  · exact (B.pos _ h).le
  exact (B.outside _ h).symm.le

def merge (A B : Block) : Block where
  s := A.s ∪ B.s
  w := fun p => A.w p + B.w p
  factor := by
    intro p hp
    exact (Finset.mem_union.mp hp).elim (A.factor p) (B.factor p)
  pos := by
    intro p hp
    rcases Finset.mem_union.mp hp with h | h
    · exact add_pos_of_pos_of_nonneg (A.pos _ h) (B.nonneg _)
    exact add_pos_of_nonneg_of_pos (A.nonneg _) (B.pos _ h)
  outside := by
    intro p hp
    rw [Finset.mem_union,not_or] at hp
    rw [A.outside _ hp.1,B.outside _ hp.2,add_zero]

lemma value_extend (B : Block) (z : ℂ) {S : Finset P} (hs : B.s ⊆ S) :
    B.value z = ∑ p ∈ S, B.w p * log ‖aeval z p‖ := by
  apply Finset.sum_subset hs
  intro p _ hp
  rw [B.outside _ hp,zero_mul]

lemma value_merge (A B : Block) (z : ℂ) :
    (A.merge B).value z = A.value z + B.value z := by
  rw [A.value_extend z (Finset.subset_union_left (s₂:=B.s)),
    B.value_extend z (Finset.subset_union_right (s₁:=A.s))]
  simp only [value,merge,add_mul,Finset.sum_add_distrib]

lemma regular_merge (A B : Block) (z : ℂ) :
    regular (A.merge B).s z ↔ regular A.s z ∧ regular B.s z := by
  constructor
  · exact fun h => ⟨fun p hp => h p (Finset.mem_union_left _ hp),
      fun p hp => h p (Finset.mem_union_right _ hp)⟩
  exact fun h p hp => (Finset.mem_union.mp hp).elim (h.1 p) (h.2 p)
end Block

/-- Exact decomposition away from zeros, preserving the entire complex zero set. -/
def Decomposed (p : P) (a : ℝ) : Prop :=
  ∃ (B : Block) (c : ℝ), 0 ≤ c ∧ ∀ z : ℂ,
    (regular B.s z ↔ aeval z p ≠ 0) ∧
    (regular B.s z → B.value z + c = a * log ‖aeval z p‖)

variable {a : ℝ}

lemma decompose_constant (h : p ≠ 0) (hd : p.natDegree = 0) (ha : 0 < a) :
    Decomposed p a := by
  refine ⟨Block.empty,a * logLead p,mul_nonneg ha.le (lead_nonneg h),fun z => ?_⟩
  have he : aeval z p = (p.leadingCoeff : ℂ) := by
    conv_lhs => rw [eq_C_of_natDegree_eq_zero hd,aeval_C]
    rw [leadingCoeff,hd]
    rfl
  rw [he]
  simp [Block.empty,regular,Block.value,lc_ne h,logLead]

lemma decompose_factor (hp : Factor p) (ha : 0 < a) : Decomposed p a := by
  refine ⟨Block.atom hp ha,0,le_rfl,fun z => ?_⟩
  simp [Block.atom,regular,Block.value]

lemma decompose_irred (hp : Irreducible p) (ha : 0 < a) : Decomposed p a := by
  rcases Nat.eq_zero_or_pos p.natDegree with hd | hd
  · exact decompose_constant hp.ne_zero hd ha
  rcases lt_or_gt_of_ne (leadingCoeff_ne_zero.mpr hp.ne_zero) with hl | hl
  · have hn : Factor (-p) :=
      ⟨(Associated.neg_right_iff.mpr (Associated.refl p)).irreducible hp,
       by rwa [natDegree_neg],by rwa [leadingCoeff_neg,neg_pos]⟩
    simpa [Decomposed] using decompose_factor hn ha
  exact decompose_factor ⟨hp,hd,hl⟩ ha

lemma Decomposed.mul (hp : Decomposed p a) (hq : Decomposed q a) :
    Decomposed (p*q) a := by
  obtain ⟨A,c,hc,hA⟩ := hp
  obtain ⟨B,d,hd,hB⟩ := hq
  refine ⟨A.merge B,c+d,add_nonneg hc hd,fun z => ?_⟩
  rw [Block.regular_merge,map_mul]
  constructor
  · rw [(hA z).1,(hB z).1,mul_ne_zero_iff]
  rintro ⟨h₁,h₂⟩
  rw [Block.value_merge,norm_mul,log_mul (norm_ne_zero_iff.mpr ((hA z).1.mp h₁))
    (norm_ne_zero_iff.mpr ((hB z).1.mp h₂)),mul_add,← (hA z).2 h₁,← (hB z).2 h₂]
  ring

/-- Arbitrary nonzero integral polynomials, including repeated factors. -/
theorem decompose (hp : p ≠ 0) (ha : 0 < a) : Decomposed p a := by
  induction p using WfDvdMonoid.induction_on_irreducible with
  | zero => exact False.elim (hp rfl)
  | unit u hu => exact decompose_constant hp (natDegree_eq_zero_of_isUnit hu) ha
  | mul q r hq hr ih => exact (decompose_irred hr ha).mul (ih hq)

variable {ι : Type*} {s : Finset ι} {Q : ι → P} {w : ι → ℝ} {D : Set ℝ} {b L : ℝ}

theorem decompose_sum (hp : ∀ i ∈ s, Q i ≠ 0) (ha : ∀ i ∈ s, 0 < w i) :
    ∃ (B : Block) (c : ℝ), 0 ≤ c ∧ ∀ z : ℂ,
      (regular B.s z ↔ ∀ i ∈ s, aeval z (Q i) ≠ 0) ∧
      (regular B.s z → B.value z + c = ∑ i ∈ s, w i * log ‖aeval z (Q i)‖) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨Block.empty,0,le_rfl,by simp [Block.empty,Block.value,regular]⟩
  | @insert i s hi ih =>
    rw [Finset.forall_mem_insert] at hp ha
    obtain ⟨A,c,hc,hA⟩ := decompose hp.1 ha.1
    obtain ⟨B,d,hd,hB⟩ := ih hp.2 ha.2
    refine ⟨A.merge B,c+d,add_nonneg hc hd,fun z => ?_⟩
    rw [Block.regular_merge,Finset.forall_mem_insert,Finset.sum_insert hi]
    refine ⟨and_congr (hA z).1 (hB z).1,?_⟩
    rintro ⟨h₁,h₂⟩
    rw [Block.value_merge,← (hA z).2 h₁,← (hB z).2 h₂]
    ring

theorem Raw.to_ordinary (h : Raw s Q w D b) :
    ∃ (A : Finset P) (u : P → ℝ), (∀ p ∈ A, p ≠ 0) ∧
      (∀ p ∈ A, (p.aroots ℂ).Nodup) ∧ (∀ p ∈ A, 0 < u p) ∧
      (∀ p ∈ A, 0 < p.natDegree) ∧ Separated A ∧
      (∀ R : P, Target R → ∀ p ∈ A, R ≠ p → ¬ R ∣ p) ∧
      ∀ x ∈ D, regular A x → dual A u b x ≤ x := by
  obtain ⟨B,c,hc,hB⟩ := decompose_sum h.1 h.2.1
  refine ⟨B.s,B.w,fun p hp => (B.factor p hp).irred.ne_zero,
    fun p hp => (B.factor p hp).simple,B.pos,fun p hp => (B.factor p hp).degree,
    fun p hp q hq => (B.factor p hp).disjoint (B.factor q hq),
    fun R hR p hp hn hd => hn ((Factor.target hR).eq_of_dvd (B.factor p hp) hd),?_⟩
  intro x hx hr
  have hx' := h.2.2 x hx ((hB x).1.mp hr)
  rw [← (hB x).2 hr] at hx'
  exact (add_le_add_right (le_add_of_nonneg_right hc) b).trans hx'

/-- Reindexing permits the use of an arbitrary finite index set. -/
theorem Raw.to_SmithDual (h : Raw s Q w (Set.Ici 0) b) : SmithDual b := by
  let e := s.equivFin.symm
  refine ⟨s.card,fun i => Q (e i),fun i => w (e i),
    fun i _ => h.1 _ (e i).property,fun i _ => h.2.1 _ (e i).property,?_⟩
  intro x hx hr
  have hn : ∀ i ∈ s, aeval (x:ℂ) (Q i) ≠ 0 := by
    intro i hi
    simpa using hr (e.symm ⟨i,hi⟩) (Finset.mem_univ _)
  have he := e.sum_comp (fun i : s => w i * log ‖aeval (x:ℂ) (Q i)‖)
  rw [he]
  exact (congrArg (b + ·) (s.sum_attach
    (fun i => w i * log ‖aeval (x:ℂ) (Q i)‖))).le.trans (h.2.2 x hx hn)


lemma SmithDual.one : SmithDual 1 := by
  apply Raw.to_SmithDual (s:={(X : P)}) (Q:=id) (w:=fun _ => 1)
  refine ⟨by simp,by simp,?_⟩
  intro x hx hr
  have hz : (x:ℂ) ≠ 0 := by simpa using hr X (Finset.mem_singleton_self _)
  have hx' : 0 < x := lt_of_le_of_ne hx (Ne.symm (by simpa using hz : x ≠ 0))
  simp only [Finset.sum_singleton,id_eq,aeval_X,one_mul,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos hx']
  linarith [log_le_sub_one_of_pos hx']

lemma SmithSup.one_le (h : SmithSup L) : 1 ≤ L := h.1 SmithDual.one

lemma SmithDual.to_ordinary (h : SmithDual b) (hb : 0 ≤ b) :
    ∃ (A : Finset P) (u : P → ℝ), Ordinary A u b ∧
      (∀ p ∈ A, 0 < u p) ∧ (∀ p ∈ A, 0 < p.natDegree) ∧ Separated A ∧
      (∀ R : P, Target R → ∀ p ∈ A, R ≠ p → ¬ R ∣ p) := by
  obtain ⟨n,Q,w,h⟩ := h
  obtain ⟨A,u,hA,hs,hu,hd,he,ht,hx⟩ := h.to_ordinary
  exact ⟨A,u,⟨hA,hs,fun p hp => (hu p hp).le,hb,fun x hpos => hx x hpos.le⟩,
    hu,hd,he,ht⟩

lemma SmithSup.near (h : SmithSup L) {t : ℝ} (ht : t < L) :
    ∃ b : ℝ, SmithDual b ∧ 0 ≤ b ∧ t ≤ b := by
  have hl : 0 < L := lt_of_lt_of_le zero_lt_one h.one_le
  obtain ⟨b,hb,h₁,_⟩ := IsLUB.exists_between h (max_lt hl ht)
  exact ⟨b,hb,(le_max_left _ _).trans h₁.le,(le_max_right _ _).trans h₁.le⟩

theorem SmithSup.sharp (h : SmithSup L) : TraceRate.SharpAt L := by
  intro ε he
  obtain ⟨b,hb,h₁,h₂⟩ := h.near (sub_lt_self L he)
  obtain ⟨A,u,ho,hp,hd,hs,_⟩ := hb.to_ordinary h₁
  exact ⟨A,u,b,ho,hp,hd,hs,h₂⟩

theorem SmithSup.approximates (h : SmithSup L) : Approximates L := by
  intro t ht
  obtain ⟨b,hb,h₁,h₂⟩ := h.near ht
  obtain ⟨A,u,ho,_,_,_,hr⟩ := hb.to_ordinary h₁
  exact ⟨A,u,b,h₂,ho,hr⟩

lemma X_target : Target X := by
  refine ⟨monic_X,irreducible_X,by simp,?_⟩
  intro z hz
  have he : z = 0 := by simpa using hz
  simp [he]

lemma X_mean : TraceExceptions.mean X = 0 := by
  simp [TraceExceptions.mean,TraceExceptions.trace]

open MeasureTheory TraceConsequences TraceRate TraceSupport TraceEmbedding

/-- The nonnegative endpoint is excluded even from the closed support. -/
theorem SmithSup.zero_gap (h : SmithSup L) {μ : Measure ℝ}
    [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (hm : Arithmetic μ) (he : TraceRate.mean μ = L) {H : ℝ} (hH : L < H)
    (hc : 4*TraceSupport.C ≤ H) {x : ℝ} (hx : x ∈ μ.support) :
    (L/log (H/L))^2/(256*(TraceSupport.C+1)^2) ≤ |x| := by
  have hl : 0 < L := lt_of_lt_of_le zero_lt_one h.one_le
  have ht : TraceExceptions.mean X < L := by rwa [X_mean]
  have hu := support_gap hm he h.approximates hH hc X_target ht
    (show (0:ℂ) ∈ (X : P).aroots ℂ by simp) hx
  simpa [X_mean,Complex.norm_real] using hu

theorem SmithSup.strict_support (h : SmithSup L) (smith : SmithBound)
    {μ : Measure ℝ} (hm : admissible μ) (he : TraceRate.mean μ ≤ L) :
    μ.support ⊆ Set.Ioc 0 TraceTail.cutoff := by
  have := hm.1
  obtain ⟨ha,hS,hK⟩ := attained smith h.sharp hm he
  have := (smith μ hm hK).1
  let H := max L (4*TraceSupport.C)+1
  have hH : L < H := lt_add_of_le_of_pos (le_max_left _ _) zero_lt_one
  have hc : 4*TraceSupport.C ≤ H :=
    (lt_add_of_le_of_pos (le_max_right _ _) zero_lt_one).le
  have hl : 0 < L := lt_of_lt_of_le zero_lt_one h.one_le
  have hlog := log_pos ((one_lt_div hl).mpr hH)
  have hC := TraceSupport.C_nn
  intro x hx
  have he' := le_antisymm he (optimality h.sharp hm)
  have hp := h.zero_gap hm.2.1 he' hH hc hx
  rw [abs_of_nonneg (hS hx).1] at hp
  exact ⟨lt_of_lt_of_le (by positivity) hp,(hS hx).2⟩

/-- External inputs are the unnormalized supremum, compact energy assertion,
and attainment. The output uses the strictly positive half-line. -/
theorem SmithSup.unique_minimum (h : SmithSup L) (smith : SmithBound)
    (hex : ∃ η : Measure ℝ, admissible η ∧ TraceRate.mean η ≤ L) :
    ∃ η : Measure ℝ, admissible η ∧ TraceRate.mean η = L ∧ energy η = 0 ∧
      IsCompact η.support ∧ η.support ⊆ Set.Ioc 0 TraceTail.cutoff ∧
      ∀ σ : Measure ℝ, admissible σ →
        L ≤ TraceRate.mean σ ∧ (TraceRate.mean σ = L ↔ σ = η) := by
  obtain ⟨η,hη,he,hz,hk,hu⟩ := TraceConsequences.unique_minimum smith h.sharp hex
  exact ⟨η,hη,he,hz,hk,h.strict_support smith hη he.le,hu⟩

#print axioms decompose
#print axioms decompose_sum
#print axioms Raw.to_ordinary
#print axioms Raw.to_SmithDual
#print axioms SmithSup.sharp
#print axioms SmithSup.approximates
#print axioms SmithSup.unique_minimum
end TraceNormalize
end
