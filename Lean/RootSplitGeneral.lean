import RootSplitEnergy
import RootSplitFinite

/-! Theorem 2 for separated configurations on the complex plane. A first
moment suffices on the primal side. No a priori countability, local
finiteness, convergence of coefficients, tightness, or circle-energy
hypotheses enter the final theorem. -/
noncomputable section
open MeasureTheory Filter Finset Real LogKernel
open scoped Topology Classical ENNReal

namespace RootSplit.Circle
variable {ι : Type*} {S : ι → Finset ℂ} {ell : ι → ℝ}
    {a W : ℕ → ι → ℝ} {A : ℕ → Finset ι} {C : ℝ}
    {μ : Measure ℂ} [IsProbabilityMeasure μ] [NullSingletonClass μ]

def potential (S : ι → Finset ℂ) (ell : ι → ℝ) (i : ι) (x : ℂ) :=
  ell i + ∑ z ∈ S i, log ‖x-z‖

omit [IsProbabilityMeasure μ] [NullSingletonClass μ] in
lemma tail_of_first (hμ : Integrable (fun x => ‖x‖) μ) :
    Integrable (fun x => log (LogKernel.d x)) μ := by
  have hh : Measurable (fun x => log (LogKernel.d x)) := by unfold LogKernel.d; fun_prop
  refine (hμ.const_mul 2).mono' hh.aestronglyMeasurable ?_
  refine Eventually.of_forall fun x => ?_
  have hu : 1 ≤ LogKernel.d x := le_add_of_nonneg_right (sq_nonneg _)
  have h₁ : LogKernel.d x ≤ (1+‖x‖)^2 := by unfold LogKernel.d; linarith [norm_nonneg x]
  have h₂ := Real.log_le_log (LogKernel.dp x) h₁
  rw [Real.log_pow] at h₂
  push_cast at h₂
  rw [Real.norm_eq_abs,abs_of_nonneg (Real.log_nonneg hu)]
  linarith [Real.log_le_sub_one_of_pos (show 0 < 1+‖x‖ by positivity)]

lemma integral_le_avg (hμ : Integrable (fun x => ‖x‖) μ) {r : ℝ} (hr : 0 < r)
    (i : ι) (hi : Integrable (potential S ell i) μ) :
    (∫ x, potential S ell i x ∂μ) ≤ avg μ S ell r i := by
  rw [← (cut_avg hr hμ S ell i).2]
  refine integral_mono_ae hi (cut_avg hr hμ S ell i).1 ?_
  have hz : ∀ᵐ x ∂μ, x ∉ (S i : Set ℂ) := by
    rw [ae_iff]
    simpa using (S i).finite_toSet.measure_zero μ
  filter_upwards [hz] with x hx
  unfold cut potential
  apply add_le_add_right
  apply sum_le_sum
  intro z hz
  have hn : x ≠ z := fun he => hx (he ▸ hz)
  exact Real.log_le_log (norm_pos_iff.mpr (sub_ne_zero.mpr hn)) (le_max_right _ _)

/-- Input (7) permits arbitrary vanishing errors and different constants
for different targets. No convergence of potentials at individual roots
is needed. -/
structure Target (S : ι → Finset ℂ) (ell : ι → ℝ)
    (A : ℕ → Finset ι) (W : ℕ → ι → ℝ) (μ : Measure ℂ) : Prop where
  first : Integrable (fun x => ‖x‖) μ
  good : LogKernel.good μ μ
  energy : 0 ≤ LogKernel.energy μ μ
  finite : ∀ i, Integrable (potential S ell i) μ
  feasible : ∀ i, 0 ≤ ∫ x, potential S ell i x ∂μ
  upper : ∃ (δ : ℕ → ℝ) (L : ℝ), Tendsto δ atTop (𝓝 0) ∧
    ∀ n, ∀ t ⊆ A n, ∀ v : ℝ, 0 < v → v ≤ 1/2 →
      (∑ i ∈ t, W n i * avg μ S ell (v^2) i) ≤ δ n + L*v

/-- In particular (7) follows from the regularized minorant with its
pointwise error, before integration. -/
theorem Target.of_pointwise (hμ : Integrable (fun x => ‖x‖) μ)
    (hg : LogKernel.good μ μ) (hE : 0 ≤ LogKernel.energy μ μ)
    (hi : ∀ i, Integrable (potential S ell i) μ)
    (hp : ∀ i, 0 ≤ ∫ x, potential S ell i x ∂μ)
    (hw : ∀ n, ∀ i ∈ A n, 0 ≤ W n i)
    {F : ℂ → ℝ} (hF : Integrable F μ) {b : ℕ → ℝ} {L : ℝ}
    (hb : Tendsto b atTop (𝓝 (∫ x, F x ∂μ)))
    (hd : ∀ n, ∀ v : ℝ, 0 < v → v ≤ 1/2 → ∀ᵐ x ∂μ,
      b n + ∑ i ∈ A n, W n i * cut S ell (v^2) i x ≤ F x + L*v) :
    Target S ell A W μ := by
  have he := hb.const_sub (∫ x, F x ∂μ)
  rw [sub_self] at he
  refine ⟨hμ,hg,hE,hi,hp,_,L,he,?_⟩
  intro n t ht v hv hl
  exact finite_dual hμ (by positivity) hF ht (hw n)
    (fun i _ => (hp i).trans (integral_le_avg hμ (by positivity) i (hi i))) (hd n v hv hl)

lemma cutoff_half {β H : ι → ℝ} (B : Budget a β (degree (centers S)) H C) (n : ℕ) :
    cutoff a β n ≤ 1/2 := by
  have hp := B.envelope_pos n
  have hh : 1 ≤ time a β n := le_add_of_nonneg_right (by positivity)
  have he := add_one_le_exp (time a β n)
  rw [cutoff,exp_neg, ← one_div]
  exact one_div_le_one_div_of_le (by norm_num) (by linarith)

/-- The common root decomposition and coefficient saturation for
all admissible targets. -/
def Identifies (S : ι → Finset ℂ) (ell : ι → ℝ) (A : ℕ → Finset ι)
    (W : ℕ → ι → ℝ) (β : ι → ℝ) (ρ : FiniteMeasure ℂ) (m : ℝ) : Prop :=
  ∀ (μ : Measure ℂ) [IsProbabilityMeasure μ] [NullSingletonClass μ],
    Target S ell A W μ →
    (ρ : Measure ℂ) = (Measure.sum fun i => ENNReal.ofReal (β i) •
      ∑ z ∈ S i, Measure.dirac z) + ENNReal.ofReal m • μ ∧
    m * LogKernel.energy μ μ = 0 ∧
    ∀ i, 0 < β i → (∫ x, potential S ell i x ∂μ) = 0

namespace Config
variable (G : Config S ell)
include G

theorem identify {β : ι → ℝ} {ρ : FiniteMeasure ℂ} {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (B : Budget (a ∘ φ) β (degree (centers S)) (complexity S ell) C)
    (hρ : Tendsto B.whole atTop (𝓝 ρ))
    (hw : ∀ n, ∀ i ∈ A n, 0 ≤ W n i)
    (ha : ∀ n i, a n i ≠ 0 → i ∈ A n ∧ a n i = W n i) :
    Identifies S ell A W β ρ (B.residualMass ρ) := by
  intro ν _ _ T
  obtain ⟨δ,L,hδ,hu⟩ := T.upper
  let v := cutoff (a ∘ φ) β
  have hv (n : ℕ) : 0 < v n := exp_pos _
  have h7 (n : ℕ) (t : Finset ι) (ht : t ⊆ A (φ n)) :
      (∑ i ∈ t, (a ∘ φ) n i * avg ν S ell (radius (a ∘ φ) β n) i) ≤
        (δ ∘ φ) n + L * v n := by
    refine le_trans ?_ (hu _ _ ht _ (hv n) (cutoff_half B n))
    apply sum_le_sum
    intro i hi
    have hlo := (T.feasible i).trans (integral_le_avg T.first
      (show 0 < v n ^ 2 from sq_pos_of_pos (hv n)) i (T.finite i))
    refine mul_le_mul_of_nonneg_right ?_ hlo
    by_cases h : a (φ n) i = 0
    · exact h.le.trans (hw _ _ (ht hi))
    · exact (ha _ _ h).2.le
  have hδ' := hδ.comp hφ.tendsto_atTop
  have hh := selected_decomposition B T.first (tail_of_first T.first) T.good T.energy hρ
    (A ∘ φ) (fun n i hi => by_contra fun hn => hi (ha (φ n) i hn).1)
    (fun _ i _ j _ => G.disj i j) (fun _ i _ j _ => G.block i j) hδ' (L:=L) h7
  refine ⟨hh.2.1,hh.2.2,?_⟩
  intro i hp
  have hlim := hδ'.add (B.cutoff_limit.const_mul L)
  rw [mul_zero,add_zero] at hlim
  refine le_antisymm (nonpos_of_mul_nonpos_right ?_ hp) (T.feasible i)
  refine le_of_tendsto_of_tendsto
    ((B.point i).mul_const (∫ x, potential S ell i x ∂ν)) hlim ?_
  filter_upwards [(B.point i).eventually (lt_mem_nhds hp)] with n hn
  have hsub : {i} ⊆ A (φ n) := singleton_subset_iff.mpr (ha _ _ (ne_of_gt hn)).1
  have hhi := h7 n {i} hsub
  rw [sum_singleton] at hhi
  exact (mul_le_mul_of_nonneg_left (integral_le_avg T.first
    (radius_pos _ _ _) i (T.finite i)) (B.nonneg n i)).trans hhi

#print axioms identify

/-- The general root-limit theorem. Every sublist choice admits a common
subsequence with (9), saturation, and uniqueness for positive diffuse
mass. A sublist never changes any coefficient, and may be empty. -/
theorem limits (hw : ∀ n, ∀ i ∈ A n, 0 ≤ W n i)
    (hb : ∀ n, ∑ i ∈ A n, W n i * complexity S ell i ≤ C)
    (ha : ∀ n i, a n i ≠ 0 → i ∈ A n ∧ a n i = W n i) :
    ∃ (φ : ℕ → ℕ) (β : ι → ℝ) (ρ : FiniteMeasure ℂ)
      (B : Budget (a ∘ φ) β (degree (centers S)) (complexity S ell) C),
      StrictMono φ ∧ Tendsto B.whole atTop (𝓝 ρ) ∧
      (∀ i, Tendsto (fun n => a (φ n) i) atTop (𝓝 (β i))) ∧
      0 ≤ B.residualMass ρ ∧ Identifies S ell A W β ρ (B.residualMass ρ) ∧
      (0 < B.residualMass ρ →
        ∀ (μ ν : Measure ℂ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
          [IsProbabilityMeasure ν] [NullSingletonClass ν],
          Target S ell A W μ → Target S ell A W ν → μ = ν) := by
  have hn (n : ℕ) (i : ι) : 0 ≤ a n i := by
    by_cases h : a n i = 0
    · exact h.ge
    · rw [(ha n i h).2]
      exact hw n i (ha n i h).1
  have hbudget (n : ℕ) (t : Finset ι) : ∑ i ∈ t, a n i * complexity S ell i ≤ C := by
    let u := t.filter fun i => a n i ≠ 0
    have hu : u ⊆ A n := fun i hi => (ha n i (mem_filter.mp hi).2).1
    have hz : ∑ i ∈ u, a n i * complexity S ell i = ∑ i ∈ t, a n i * complexity S ell i := by
      refine sum_subset (filter_subset _ _) fun i hi h => ?_
      have h₀ : a n i = 0 := by_contra fun h₀ => h (mem_filter.mpr ⟨hi,h₀⟩)
      rw [h₀,zero_mul]
    rw [← hz]
    have hlo (i : ι) (hi : i ∈ A n) (_ : i ∉ u) : 0 ≤ W n i * complexity S ell i :=
      mul_nonneg (hw n i hi) ((zero_le_one.trans (G.degree_one i)).trans (G.degree_le i))
    refine le_trans (le_of_eq ?_) ((sum_le_sum_of_subset_of_nonneg hu hlo).trans (hb n))
    exact sum_congr rfl fun i hi => by rw [(ha n i (mem_filter.mp hi).2).2]
  obtain ⟨φ,β,ρ,B,hφ,hρ⟩ := extract hn G.degree_one G.degree_le G.finite hbudget G.log_le
  have hu := G.identify hφ B hρ hw ha
  refine ⟨φ,β,ρ,B,hφ,hρ,B.point,measureReal_nonneg,hu,?_⟩
  intro hp ν τ _ _ _ _ T₁ T₂
  have he : (B.limitAtoms : Measure ℂ) + scale (B.residualMass ρ) ν =
      (B.limitAtoms : Measure ℂ) + scale (B.residualMass ρ) τ :=
    (hu ν T₁).1.symm.trans (hu τ T₂).1
  have he' := congrArg (fun w : Measure ℂ => w - (B.limitAtoms : Measure ℂ)) he
  apply scale_cancel hp
  simpa only [add_comm (B.limitAtoms : Measure ℂ),Measure.add_sub_cancel] using he'

#print axioms limits

end Config
#print axioms Target.of_pointwise
end RootSplit.Circle
