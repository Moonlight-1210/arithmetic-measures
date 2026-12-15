import LogKernel
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-!
An equality criterion on the whole plane. The monomial tests from the
kernel expansion determine the pushed-forward measures on a compact cube.
-/
noncomputable section
open MeasureTheory Real Filter Finset
open scoped Classical
namespace LogKernel

abbrev Cube := Fin 6 → Set.Icc (-1:ℝ) 1
def embed (x : ℂ) : Cube := fun i => ⟨v i x,abs_le.mp (v_bound i x)⟩

lemma emb_meas : Measurable embed := measurable_pi_lambda _ (fun i => (vm i).subtype_mk)

lemma emb_inj : Function.Injective embed := by
  intro x y he
  have hv (i : Fin 6) : v i x = v i y := congrArg Subtype.val (congrFun he i)
  by_contra h
  have heq : K x y = 1 := by
    rw [gram]
    simp_rw [hv, ← gram]
    simp [K]
  exact (K_lt h).ne heq

def coord (i : Fin 6) : C(Cube,ℝ) :=
  ⟨fun x => (x i).val, continuous_subtype_val.comp (continuous_apply _)⟩

def word {n : ℕ} (w : Fin n → Fin 6) : C(Cube,ℝ) :=
  ⟨fun x => ∏ j, coord (w j) x, by fun_prop⟩

variable (ρ σ : Measure Cube) [IsFiniteMeasure ρ] [IsFiniteMeasure σ]

def Agree (f : C(Cube,ℝ)) : Prop :=
  ∀ (n : ℕ) (w : Fin n → Fin 6),
    (∫ x, f x * word w x ∂ρ) = ∫ x, f x * word w x ∂σ

lemma cube_int (f : C(Cube,ℝ)) : Integrable f ρ :=
  f.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)

def preserving : Subalgebra ℝ C(Cube,ℝ) where
  carrier := {f | ∀ g, Agree ρ σ g → Agree ρ σ (f*g)}
  mul_mem' := by
    intro f h hf hh g hg
    rw [mul_assoc]
    exact hf _ (hh _ hg)
  add_mem' := by
    intro f h hf hh g hg n w
    have ha (a : Measure Cube) [IsFiniteMeasure a] :
        (∫ x, ((f+h)*g) x * word w x ∂a) =
        (∫ x, (f*g) x * word w x ∂a) + (∫ x, (h*g) x * word w x ∂a) := by
      rw [add_mul]
      simp only [ContinuousMap.add_apply,add_mul]
      exact integral_add (cube_int a ((f*g)*word w)) (cube_int a ((h*g)*word w))
    rw [ha,ha,hf g hg n w,hh g hg n w]
  algebraMap_mem' := by
    intro r g hg n w
    change (∫ x, r * g x * word w x ∂ρ) = ∫ x, r * g x * word w x ∂σ
    simp_rw [mul_assoc,integral_const_mul,hg n w]

lemma separates : (preserving ρ σ).SeparatesPoints := by
  intro x y h
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  refine ⟨coord i,⟨coord i,?_,rfl⟩,fun he => hi (Subtype.ext he)⟩
  intro g hg n w
  let w' : Fin (n+1) → Fin 6 := Fin.cons i w
  have hx (z : Cube) : (coord i * g) z * word w z = g z * word w' z := by
    simp [word,w',Fin.prod_univ_succ]
    ring
  simp_rw [hx]
  exact hg _ _

lemma cube_cont : Continuous (fun f : C(Cube,ℝ) => ∫ x, f x ∂ρ) := by
  have hl : LipschitzWith (ρ Set.univ).toNNReal (fun f : C(Cube,ℝ) => ∫ x, f x ∂ρ) := by
    apply LipschitzWith.of_dist_le_mul
    intro f g
    rw [dist_eq_norm,dist_eq_norm,← integral_sub (cube_int ρ f) (cube_int ρ g),mul_comm]
    exact norm_integral_le_of_norm_le_const (C:=‖f-g‖)
      (Eventually.of_forall (fun z => ContinuousMap.norm_coe_le_norm (f-g) z))
  exact hl.continuous

theorem cube_ext (h : Agree ρ σ 1) : ρ = σ := by
  have sub : (preserving ρ σ : Set C(Cube,ℝ)) ⊆
      {f | (∫ x, f x ∂ρ) = ∫ x, f x ∂σ} := by
    intro f hf
    have hv := hf 1 h 0 (fun i => Fin.elim0 i)
    simpa [word] using hv
  have cl := closure_minimal sub (isClosed_eq (cube_cont ρ) (cube_cont σ))
  apply Measure.ext_of_integral_eq_on_compactlySupported
  intro f
  exact cl (ContinuousMap.continuousMap_mem_subalgebra_closure_of_separatesPoints
    (preserving ρ σ) (separates ρ σ) f.toContinuousMap)

variable (μ ν : Measure ℂ) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
  [NullSingletonClass μ] [NullSingletonClass ν]

theorem equality_iff (hm : Integrable (fun x => log (d x)) μ)
    (hn : Integrable (fun x => log (d x)) ν)
    (hmm : good μ μ) (hnn : good ν ν) (hmn : good μ ν)
    (heq : μ.real Set.univ = ν.real Set.univ) :
    energy μ μ + energy ν ν - 2*energy μ ν = 0 ↔ μ = ν := by
  constructor
  · intro hz
    apply (emb_meas.measurableEmbedding emb_inj).map_injective
    apply cube_ext
    intro n w
    simp only [ContinuousMap.one_apply,one_mul]
    rw [integral_map emb_meas.aemeasurable (word w).continuous.aestronglyMeasurable,
      integral_map emb_meas.aemeasurable (word w).continuous.aestronglyMeasurable]
    cases n with
    | zero => simpa [word] using heq
    | succ k => exact equality_moments μ ν hm hn hmm hnn hmn heq hz w
  · rintro rfl
    ring

#print axioms cube_ext
#print axioms equality_iff
end LogKernel
