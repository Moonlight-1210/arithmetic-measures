import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
A theorem of alternatives for linear tests on a compact space. The
index type is arbitrary. Finite lists in the dual may use repetitions.
The hypothesis is pointwise, with no assumed minimizer or dual measure.
-/
noncomputable section
open MeasureTheory Set Filter
open scoped Classical Topology
namespace CompactDual

variable {X : Type*} [TopologicalSpace X] [T2Space X] [MeasurableSpace X]
    [BorelSpace X] [CompactSpace X]

def expect (f : C(X,ℝ)) (μ : ProbabilityMeasure X) : ℝ :=
  ∫ x, f x ∂(μ : Measure X)

omit [T2Space X] in
lemma cont (f : C(X,ℝ)) : Continuous (expect f) := by
  exact (ProbabilityMeasure.continuous_iff_forall_continuous_integral
    (μs:=id)).mp continuous_id (BoundedContinuousFunction.mkOfCompact f)

omit [T2Space X] in
lemma lin (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a+b=1)
    (μ ν : ProbabilityMeasure X) :
    ∃ ρ : ProbabilityMeasure X, ∀ f : C(X,ℝ),
      expect f ρ = a*expect f μ + b*expect f ν := by
  let m := ENNReal.ofReal a • (μ : Measure X) + ENNReal.ofReal b • (ν : Measure X)
  have hp : IsProbabilityMeasure m := by
    constructor
    unfold m
    rw [Measure.add_apply,Measure.smul_apply,Measure.smul_apply,
      measure_univ,measure_univ,smul_eq_mul,smul_eq_mul,mul_one,mul_one,
      ← ENNReal.ofReal_add ha hb,h,ENNReal.ofReal_one]
  refine ⟨⟨m,hp⟩,fun f => ?_⟩
  have hi (γ : ProbabilityMeasure X) : Integrable f (γ:Measure X) :=
    f.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
  change (∫ x, f x ∂m) = _
  unfold m expect
  rw [integral_add_measure ((hi μ).smul_measure ENNReal.ofReal_ne_top)
    ((hi ν).smul_measure ENNReal.ofReal_ne_top),integral_smul_measure,
    integral_smul_measure, ENNReal.toReal_ofReal ha, ENNReal.toReal_ofReal hb,
    smul_eq_mul,smul_eq_mul]

variable {ι : Type*}

omit [T2Space X] in
lemma convex_range (f : ι → C(X,ℝ)) :
    Convex ℝ (Set.range (fun μ : ProbabilityMeasure X => fun i => expect (f i) μ)) := by
  rintro _ ⟨μ,rfl⟩ _ ⟨ν,rfl⟩ a b ha hb hab
  obtain ⟨ρ,hρ⟩ := lin a b ha hb hab μ ν
  exact ⟨ρ,funext (fun i => hρ (f i))⟩

lemma positive_weights [Fintype ι] (L : (ι → ℝ) →L[ℝ] ℝ) (v : ℝ)
    (hl : ∀ z ∈ Ici (0 : ι → ℝ), v < L z) :
    ∃ w : ι → ℝ, (∀ i, 0 ≤ w i) ∧ ∀ z, L z = ∑ i, w i * z i := by
  let e := fun i => Pi.single (M:=fun _ : ι => ℝ) i 1
  refine ⟨fun i => L (e i),?_,?_⟩
  · intro i
    by_contra! hn
    obtain ⟨n,hn'⟩ := exists_nat_gt (v / L (e i))
    have hne : (0:ι→ℝ) ≤ (n:ℝ) • e i := by
      intro j
      simp [e,Pi.single_apply]
      split_ifs <;> simp
    have hm := hl _ hne
    rw [map_smul,smul_eq_mul] at hm
    exact (not_lt_of_ge ((div_lt_iff_of_neg hn).mp hn').le) hm
  · intro z
    have hz : (∑ i, z i • e i) = z := by
      ext j
      simp [e,Finset.sum_apply,Pi.single_apply]
    calc
      L z = L (∑ i, z i • e i) := congrArg L hz.symm
      _ = _ := by simp [map_sum,mul_comm]

theorem feasible [Fintype ι] (f : ι → C(X,ℝ))
    (h : ∀ w : ι → ℝ, (∀ i, 0 ≤ w i) → ∃ x : X, 0 ≤ ∑ i, w i * f i x) :
    ∃ μ : ProbabilityMeasure X, ∀ i, 0 ≤ expect (f i) μ := by
  let G := fun μ : ProbabilityMeasure X => fun i => expect (f i) μ
  by_contra! hn
  have hc : Continuous G := continuous_pi fun i => cont _
  have hd : Disjoint (range G) (Ici (0 : ι → ℝ)) := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨μ,rfl⟩ hh
    obtain ⟨i,hi⟩ := hn μ
    exact hi.not_ge (hh i)
  obtain ⟨L,u,v,hL,hu,hv⟩ := geometric_hahn_banach_compact_closed
    (convex_range f) (isCompact_range hc) (convex_Ici _) isClosed_Ici hd
  obtain ⟨w,hw,hrep⟩ := positive_weights L v hv
  obtain ⟨x,hx⟩ := h w hw
  let μ : ProbabilityMeasure X := ⟨Measure.dirac x,inferInstance⟩
  have he (i : ι) : G μ i = f i x := by
    change (∫ y, f i y ∂Measure.dirac x) = _
    simp
  have h₀ := hv 0 (Set.self_mem_Ici)
  rw [map_zero] at h₀
  have h₁ := hL (G μ) (mem_range_self μ)
  simp_rw [hrep,he] at h₁
  linarith

theorem all_tests (f : ι → C(X,ℝ))
    (h : ∀ (n : ℕ) (t : Fin n → ι) (w : Fin n → ℝ), (∀ i, 0 ≤ w i) →
      ∃ x : X, 0 ≤ ∑ i, w i * f (t i) x) :
    ∃ μ : ProbabilityMeasure X, ∀ i, 0 ≤ expect (f i) μ := by
  let S := fun i => {μ : ProbabilityMeasure X | 0 ≤ expect (f i) μ}
  have hc (i : ι) : IsClosed (S i) := isClosed_le continuous_const (cont _)
  have hs (s : Finset ι) : (univ ∩ ⋂ i ∈ s, S i).Nonempty := by
    let e := s.equivFin.symm
    obtain ⟨μ,hμ⟩ := feasible (fun j => f (e j)) (h s.card (fun j => (e j).val))
    refine ⟨μ,mem_univ _,mem_iInter.mpr fun i => mem_iInter.mpr fun hi => ?_⟩
    obtain ⟨j,hj⟩ := e.surjective ⟨i,hi⟩
    change 0 ≤ expect (f i) μ
    simpa only [hj] using hμ j
  obtain ⟨μ,_,hμ⟩ := isCompact_univ.inter_iInter_nonempty S hc hs
  exact ⟨μ,mem_iInter.mp hμ⟩

#print axioms positive_weights
#print axioms feasible
#print axioms all_tests
end CompactDual
