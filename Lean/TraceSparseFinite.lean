import TraceRepulsionMain

noncomputable section
open MeasureTheory Filter Polynomial TraceRoots TraceExceptions TraceNormalize TraceEmpirical
open Real SmithEnergy TraceLimit
open scoped Classical ENNReal Topology
namespace TraceRepulsion
namespace Sparse


def block (R S : P) (f : ℂ → ℂ → ℝ) :=
  (∑ z ∈ rootsOf R, ∑ w ∈ rootsOf S, f z w) / ((R.natDegree:ℝ)*S.natDegree)

variable {R S : P}

lemma block_add (R S : P) (f g : ℂ → ℂ → ℝ) :
    block R S (fun z w => f z w + g z w) = block R S f + block R S g := by
  simp only [block,Finset.sum_add_distrib,add_div]

lemma block_scale (R S : P) (b : ℝ) (f : ℂ → ℂ → ℝ) :
    block R S (fun z w => b * f z w) = b * block R S f := by
  simp only [block,← Finset.mul_sum,mul_div_assoc]

lemma block_mono {f g : ℂ → ℂ → ℝ}
    (h : ∀ z ∈ rootsOf R, ∀ w ∈ rootsOf S, f z w ≤ g z w) :
    block R S f ≤ block R S g :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum fun z hz =>
    Finset.sum_le_sum (h z hz)) (by positivity)

lemma block_fst (hR : Target R) (hS : Target S) (f : ℝ → ℝ) :
    block R S (fun z _ => f z.re) = ∫ x, f x ∂(law R hR : Measure ℝ) := by
  have hd : (S.natDegree:ℝ) ≠ 0 := by exact_mod_cast hS.pos.ne'
  rw [law_sum hR]
  simp only [block,Finset.sum_const,nsmul_eq_mul,count_roots (Factor.target hS).simple,
    ← Finset.mul_sum]
  field_simp

lemma block_snd (hR : Target R) (hS : Target S) (f : ℝ → ℝ) :
    block R S (fun _ w => f w.re) = ∫ x, f x ∂(law S hS : Measure ℝ) := by
  have hd : (R.natDegree:ℝ) ≠ 0 := by exact_mod_cast hR.pos.ne'
  rw [law_sum hS]
  simp only [block,Finset.sum_const,nsmul_eq_mul,count_roots (Factor.target hR).simple]
  field_simp

lemma block_cut (hR : Target R) (hS : Target S) (N : ℕ) :
    block R S (fun z w => cut N (z.re,w.re)) =
      ∫ p, cut N p ∂(law R hR : Measure ℝ).prod (law S hS : Measure ℝ) := by
  have hc : Integrable (cut N) ((law R hR : Measure ℝ).prod (law S hS : Measure ℝ)) :=
    (integrable_prod_iff (cut_cont N).aestronglyMeasurable).mpr
      ⟨Eventually.of_forall fun _ => law_integrable hS _,law_integrable hR _⟩
  rw [integral_prod _ hc,law_sum hR]
  simp_rw [law_sum hS]
  rw [← Finset.sum_div,div_div,mul_comm (S.natDegree : ℝ)]
  rfl

def roof (N : ℕ) (x : ℝ) := 2 * a x - min (N:ℝ) (a x)
def constant (N : ℕ) := 2 * (N:ℝ) + trunc N (0,0)

lemma point_bound (N : ℕ) (x y u : ℝ) (hu : 0 ≤ u) (hu' : u ≤ 1) :
    2 * (u * |log (|x-y|)|) + 2 * log |x-y| + cut N (x,y) ≤
      roof N x + roof N y + constant N * u := by
  have h₀ : 2 * log |x-y| + cut N (x,y) ≤ roof N x + roof N y := by
    have hl := cut_le N (x,y)
    simp only [L] at hl
    unfold roof
    linarith [min_le_right (N:ℝ) (a x),min_le_right (N:ℝ) (a y)]
  have h₁ : 2 * |log (|x-y|)| + 2 * log |x-y| + cut N (x,y) ≤
      roof N x + roof N y + constant N := by
    have hm := (cut_trunc N (x,y)).trans (maximal N 0 x y)
    have hl := L_nonneg (x,y)
    simp only [L] at hl
    unfold roof constant
    rcases le_total 0 (log |x-y|) with h|h
    · rw [abs_of_nonneg h]
      linarith [min_le_left (N:ℝ) (a x),min_le_left (N:ℝ) (a y)]
    rw [abs_of_nonpos h]
    linarith [min_le_left (N:ℝ) (a x),min_le_left (N:ℝ) (a y),a_nonneg x,a_nonneg y]
  linarith [mul_le_mul_of_nonneg_left h₀ (sub_nonneg.mpr hu'),mul_le_mul_of_nonneg_left h₁ hu]

def weighted (R S : P) (v : ℂ → ℂ → ℝ) :=
  block R S (fun z w => v z w * |log ‖z-w‖|)

theorem finite_bound (hR : Target R) (hS : Target S) (N : ℕ) (v : ℂ → ℂ → ℝ)
    (hv : ∀ z ∈ rootsOf R, ∀ w ∈ rootsOf S, v z w ∈ Set.Icc 0 1) :
    2 * weighted R S v ≤
      (∫ x, roof N x ∂(law R hR : Measure ℝ)) + (∫ x, roof N x ∂(law S hS : Measure ℝ)) +
      constant N * block R S v -
      (∫ p, cut N p ∂(law R hR : Measure ℝ).prod (law S hS : Measure ℝ)) := by
  have h : block R S (fun z w => 2 * (v z w * |log ‖z-w‖|) + 2 * log ‖z-w‖ +
      cut N (z.re,w.re)) ≤
      block R S (fun z w => roof N z.re + roof N w.re + constant N * v z w) := by
    refine block_mono fun z hz w hw => ?_
    have h₁ := (hR.real z (by simpa [rootsOf] using hz)).1
    have h₂ := (hS.real w (by simpa [rootsOf] using hw)).1
    rw [show z - w = ((z.re-w.re:ℝ) : ℂ) by rw [Complex.ofReal_sub,←h₁,←h₂],
      Complex.norm_real,Real.norm_eq_abs]
    exact point_bound N _ _ _ (hv z hz w hw).1 (hv z hz w hw).2
  rw [block_add,block_add,block_scale,block_scale,block_cut hR hS,block_add,block_add,
    block_fst hR hS (roof N),block_snd hR hS (roof N),block_scale] at h
  have hp : 0 ≤ block R S (fun z w => log ‖z-w‖) := pair_nn hR hS
  unfold weighted
  linarith

#print axioms finite_bound
end Sparse
end TraceRepulsion
