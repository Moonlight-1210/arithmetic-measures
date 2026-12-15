import SmithEnergyTrunc

/-!
Smith's compact arithmetic energy bound without a regularization
hypothesis. The nonnegative partial sums are uniformly integrable
in the monotone sense, forcing a null diagonal and finite log energy.
-/
noncomputable section
open MeasureTheory Real TraceConsequences Filter LogKernel TraceEmbedding
open scoped Classical Topology ENNReal
namespace SmithEnergy

variable {μ : Measure ℝ}

def G (p : ℝ×ℝ) := ⨆ n, ENNReal.ofReal (trunc n p)

lemma meas_G : Measurable G := Measurable.iSup (fun n => (meas_trunc n).ennreal_ofReal)

lemma G_bound (hm : admissible μ) (hk : IsCompact μ.support) :
    (∫⁻ p, G p ∂μ.prod μ) ≤ ENNReal.ofReal (2*∫ x, a x ∂μ) := by
  have := hm.1
  unfold G
  rw [lintegral_iSup' (f := fun n p => ENNReal.ofReal (trunc n p))
    (fun n => (meas_trunc n).ennreal_ofReal.aemeasurable)
    (Eventually.of_forall (fun p n m h => ENNReal.ofReal_le_ofReal (trunc_mono p h)))]
  refine iSup_le (fun n => ?_)
  rw [← ofReal_integral_eq_lintegral_ofReal (trunc_int μ n)
    (Eventually.of_forall (trunc_nonneg n))]
  exact ENNReal.ofReal_le_ofReal (trunc_le n hm hk)

/-- The finite tails have their maximum on the diagonal. -/
lemma maximal (n : ℕ) (x y z : ℝ) : trunc n (y,z) ≤ trunc n (x,x) := by
  unfold trunc tail
  apply Finset.sum_le_sum
  intro j _
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply pow_le_pow_left₀ (K_nn _ _)
  have hp := mul_pos (dp (y:ℂ)) (dp (z:ℂ))
  simp only [K,sub_self,norm_zero,zero_pow (by decide : 2≠0),zero_div,sub_zero]
  exact sub_le_self _ (div_nonneg (sq_nonneg _) hp.le)

lemma a_nonneg (x : ℝ) : 0 ≤ a x := Real.log_nonneg (le_add_of_nonneg_right (sq_nonneg _))

/-- Compare the diagonal to the off-diagonal limit at arbitrarily
short distance. This avoids separately invoking the harmonic series. -/
lemma infinite_diag (x : ℝ) : G (x,x) = ⊤ := by
  by_contra h
  let c := (G (x,x)).toReal
  have hn : 0 ≤ c := ENNReal.toReal_nonneg
  let y := exp (-(c+1))
  have hy : 0 < y := exp_pos _
  have ht (n : ℕ) : trunc n (0,y) ≤ c := by
    apply (maximal n x 0 y).trans
    exact (ENNReal.ofReal_le_iff_le_toReal h).mp
      (le_iSup (fun k => ENNReal.ofReal (trunc k (x,x))) n)
  have hh := le_of_tendsto (trunc_limit hy.ne) (Eventually.of_forall ht)
  simp only [L,zero_sub,abs_neg,abs_of_pos hy] at hh
  rw [show log y = -(c+1) by exact log_exp _] at hh
  linarith [a_nonneg 0,a_nonneg y]

lemma diffuse (hm : admissible μ) (hk : IsCompact μ.support) : NullSingletonClass μ := by
  have := hm.1
  have hl := ae_lt_top meas_G (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (G_bound hm hk))
  constructor
  intro x
  have ht : μ.prod μ {(x,x)} = 0 := by
    refine measure_mono_null ?_ (ae_iff.mp hl)
    intro p hp
    obtain rfl := Set.mem_singleton_iff.mp hp
    simp [infinite_diag]
  rw [← Set.singleton_prod_singleton,Measure.prod_prod] at ht
  exact (mul_eq_zero.mp ht).elim id id

lemma bound_L (p : ℝ×ℝ) : ENNReal.ofReal (L p) ≤ G p := by
  obtain ⟨x,y⟩ := p
  by_cases h : x = y
  · rw [h,infinite_diag]
    exact le_top
  apply le_of_tendsto (ENNReal.tendsto_ofReal (trunc_limit h))
  exact Eventually.of_forall fun n => le_iSup (fun k => ENNReal.ofReal (trunc k (x,y))) n

lemma L_nonneg (p : ℝ×ℝ) : 0 ≤ L p := by
  obtain ⟨x,y⟩ := p
  by_cases h : x = y
  · simp [L,h]; linarith [a_nonneg y]
  exact ge_of_tendsto (trunc_limit h) (Eventually.of_forall (fun n => trunc_nonneg n (x,y)))

lemma L_bound (hm : admissible μ) (hk : IsCompact μ.support) :
    Integrable L (μ.prod μ) ∧ (∫ p, L p ∂μ.prod μ) ≤ 2 * ∫ x, a x ∂μ := by
  have hL : Measurable L := by
    have ha := cont_a
    unfold L
    fun_prop
  have hi := (lintegral_mono bound_L).trans (G_bound hm hk)
  have hp : 0 ≤ᵐ[μ.prod μ] L := Eventually.of_forall L_nonneg
  have hL' : Integrable L (μ.prod μ) :=
    ⟨hL.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal hp).mpr
      (lt_of_le_of_lt hi ENNReal.ofReal_lt_top)⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hL' hp] at hi
  exact ⟨hL',(ENNReal.ofReal_le_ofReal_iff
    (mul_nonneg (by norm_num) (integral_nonneg a_nonneg))).mp hi⟩

/-- The precise proposition used by TraceConsequences. -/
theorem smithBound : TraceConsequences.SmithBound := by
  intro μ hm hk
  have := hm.1
  obtain ⟨hl,he⟩ := L_bound hm hk
  have h₁ := (a_int hm).comp_fst μ
  have h₂ := (a_int hm).comp_snd μ
  have h₃ : TraceGood.finiteLog μ := by
    have hi := (((h₁.add h₂).sub hl).div_const (2:ℝ))
    refine hi.congr (Eventually.of_forall ?_)
    intro p
    simp only [Pi.sub_apply,Pi.add_apply,L]
    ring
  refine ⟨diffuse hm hk,h₃,?_⟩
  unfold L at he
  unfold TraceGood.finiteLog at h₃
  rw [integral_sub (by exact h₁.add h₂) (h₃.const_mul 2),integral_const_mul,
    integral_add h₁ h₂,integral_fun_fst a,integral_fun_snd a,
    probReal_univ,one_smul] at he
  unfold TraceEmbedding.energy
  linarith

/-- The only remaining premise here is the finite-dual approximation
at the target level, not an outside energy assertion. -/
theorem rigidity {L : ℝ} {μ ν : Measure ℝ} (h : TraceRate.SharpAt L)
    (hm : admissible μ) (hn : admissible ν)
    (he : TraceRate.mean μ ≤ L) (hf : TraceRate.mean ν ≤ L) :
    μ = ν ∧ TraceEmbedding.energy μ = 0 ∧
    μ.support ⊆ Set.Icc 0 TraceTail.cutoff ∧ IsCompact μ.support :=
  TraceConsequences.rigidity smithBound h hm hn he hf

theorem unique_minimum {L : ℝ} (h : TraceRate.SharpAt L)
    (hex : ∃ η : Measure ℝ, admissible η ∧ TraceRate.mean η ≤ L) :
    ∃ η : Measure ℝ, admissible η ∧ TraceRate.mean η = L ∧ TraceEmbedding.energy η = 0 ∧
      IsCompact η.support ∧ ∀ σ : Measure ℝ, admissible σ →
      L ≤ TraceRate.mean σ ∧ (TraceRate.mean σ = L ↔ σ = η) :=
  TraceConsequences.unique_minimum smithBound h hex

theorem compact_gap {L δ : ℝ} {μ ν : Measure ℝ} (h : TraceRate.SharpAt L)
    (hm : admissible μ) (hn : admissible ν)
    (hkm : IsCompact μ.support) (hkn : IsCompact ν.support)
    (hδ : 0 < δ) (hsmall : δ ≤ TraceRate.δ₀)
    (he : TraceRate.mean μ ≤ L+δ) (hf : TraceRate.mean ν ≤ L+δ) :
    LogKernel.gap (emb μ) (emb ν) ≤ 4*(TraceRate.constant (L+1) / log (log (1/δ))) :=
  TraceConsequences.compact_gap smithBound h hm hn hkm hkn hδ hsmall he hf

#print axioms unique_minimum
#print axioms compact_gap
#print axioms G_bound
#print axioms infinite_diag
#print axioms diffuse
#print axioms L_bound
#print axioms smithBound
#print axioms rigidity
end SmithEnergy
