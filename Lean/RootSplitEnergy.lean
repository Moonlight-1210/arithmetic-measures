import RootSplitCircle
import WeightedEnergy

/-! Derivation of (8) for arbitrary finite configurations.  The compact
support on the primal side is weakened to a first-moment assumption. -/
noncomputable section
open MeasureTheory Filter Finset Real LogKernel TraceCircleMeasure
open scoped Topology Classical ENNReal

namespace RootSplit.Circle
variable {ι : Type*} {S : ι → Finset ℂ} {ell w : ι → ℝ}
  {μ : Measure ℂ} {r : ℝ}

def avg (μ : Measure ℂ) (S : ι → Finset ℂ) (ell : ι → ℝ) (r : ℝ) (i : ι) : ℝ :=
  ell i + ∑ z ∈ S i, ∫ x, log (max r ‖x-z‖) ∂μ

lemma circle_mix (S : ι → Finset ℂ) (i : ι) (r : ℝ) :
    (circles S r i : Measure ℂ) =
    LogMixture.mix (S i) (fun _ => 1) (fun z => ω z r) := by
  simp [circles,LogMixture.mix]

lemma circle_log_moment (S : ι → Finset ℂ) (i : ι) (r : ℝ) :
    Integrable (fun x => log (LogKernel.d x)) (circles S r i : Measure ℂ) := by
  rw [circle_mix]
  exact LogMixture.integrable _ (fun _ _ => tail_int _ _)

lemma cross_avg [IsFiniteMeasure μ] (hμ : Integrable (fun x => ‖x‖) μ)
    (hr : 0 < r) (S : ι → Finset ℂ) (ell : ι → ℝ) (i : ι) :
    good μ (circles S r i) ∧ energy μ (circles S r i) = avg μ S ell r i - ell i := by
  rw [circle_mix]
  have h := LogMixture.right (ν:=μ) (s:=S i) (w:=fun _ => 1)
    (f:=fun z => ω z r) (fun _ _ => zero_le_one) (fun _ _ => by infer_instance)
    (fun z _ => mixed_good _ hμ z hr)
  refine ⟨h.1,h.2.trans ?_⟩
  simp only [one_mul,avg,add_sub_cancel_left]
  refine sum_congr rfl fun z _ => mixed_energy _ hμ z hr

lemma block_energy (hr : 0 < r) (S : ι → Finset ℂ) (i j : ι) :
    good (circles S r i) (circles S r j) ∧ energy (circles S r i) (circles S r j) =
      TracePoisson.pairBlock (S i) (S j) r r := by
  have inner (z : ℂ) : good (ω z r) (circles S r j) ∧ energy (ω z r) (circles S r j) =
      ∑ u ∈ S j, TracePoisson.pair z u r r := by
    rw [circle_mix]
    have h := LogMixture.right (ν:=ω z r) (s:=S j) (w:=fun _ => 1)
      (f:=fun u => ω u r) (fun _ _ => zero_le_one) (fun _ _ => by infer_instance)
      (fun u _ => circle_good z u hr hr)
    refine ⟨h.1,h.2.trans ?_⟩
    simp only [one_mul]
    exact sum_congr rfl fun u _ => TraceCircleMeasure.circle_energy z u hr hr
  rw [circle_mix S i]
  have h := LogMixture.left (ν:=(circles S r j : Measure ℂ)) (s:=S i) (w:=fun _ => 1)
    (f:=fun z => ω z r) (fun _ _ => zero_le_one) (fun _ _ => by infer_instance)
    (fun z _ => (inner z).1)
  refine ⟨h.1,h.2.trans ?_⟩
  simp only [one_mul]
  exact sum_congr rfl fun z _ => (inner z).2

lemma scaled_energy {ν : Measure ℂ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {M : ℝ} (hM : 0 ≤ M) (hh : good μ ν) :
    good (scale M μ) ν ∧ energy (scale M μ) ν = M * energy μ ν := by
  unfold good energy scale at *
  rw [Measure.prod_smul_left,integral_smul_measure,ENNReal.toReal_ofReal hM,smul_eq_mul]
  exact ⟨hh.smul_measure ENNReal.ofReal_ne_top,rfl⟩

lemma scaled_self [IsFiniteMeasure μ] {M : ℝ} (hM : 0 ≤ M) (hh : good μ μ) :
    good (scale M μ) (scale M μ) ∧ energy (scale M μ) (scale M μ) = M^2 * energy μ μ := by
  have h := scaled_energy hM hh
  have h' := LogMixture.exchange h.1
  have h'' := scaled_energy hM h'.1
  refine ⟨h''.1,h''.2.trans ?_⟩
  rw [h'.2,h.2,pow_two,mul_assoc]

theorem finite_energy (s : Finset ι) (S : ι → Finset ℂ) (ell w : ι → ℝ)
    (hr : 0 < r) [IsProbabilityMeasure μ]
    (hμ : Integrable (fun x => ‖x‖) μ)
    (ht : Integrable (fun x => log (LogKernel.d x)) μ) (hg : good μ μ)
    (hw : ∀ i ∈ s, 0 ≤ w i)
    (hs : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (S i) (S j))
    (hc : ∀ i ∈ s, ∀ j ∈ s, TracePoisson.integralBlock (S i) (S j) (ell i) (ell j))
    {M : ℝ} (hm : M = ∑ i ∈ s, w i * ((S i).card:ℝ)) :
    let σ := LogMixture.mix s w (fun i => (circles S r i : Measure ℂ))
    RegularPair (scale M μ) σ ∧
    gap (scale M μ) σ + M^2 * energy μ μ ≤
      2*M*(∑ i ∈ s, w i * avg μ S ell r i) +
      ∑ i ∈ s, (w i)^2 * ((S i).card:ℝ) * log (1/r) := by
  let f := fun i => (circles S r i : Measure ℂ)
  have hf (i : ι) (_hi : i ∈ s) : IsFiniteMeasure (f i) := by unfold f; infer_instance
  have hm0 : 0 ≤ M := by
    rw [hm]
    exact sum_nonneg fun i hi => mul_nonneg (hw i hi) (by positivity)
  have := LogMixture.finite w hf
  have hmass : (scale M μ).real Set.univ = (LogMixture.mix s w f).real Set.univ := by
    rw [LogMixture.mass hw hf,scale,measureReal_def,Measure.smul_apply,smul_eq_mul,
      measure_univ,mul_one,ENNReal.toReal_ofReal hm0,hm]
    refine sum_congr rfl fun i _ => ?_
    have he := congrFun (same_degree S r) i
    rw [centers_degree] at he
    exact congrArg (w i * ·) he.symm
  have ha := scaled_self hm0 hg
  have hb := LogMixture.self hw hf (fun i _ j _ => (block_energy hr S i j).1)
  have hmix := LogMixture.right hw hf (fun i _ => (cross_avg hμ hr S ell i).1)
  have hab := scaled_energy hm0 hmix.1
  refine ⟨⟨ht.smul_measure ENNReal.ofReal_ne_top,
    LogMixture.integrable w (fun i _ => circle_log_moment S i r),
    ha.1,hb.1,hab.1,hmass⟩,?_⟩
  have hcross : (∑ i ∈ s, w i * energy μ (f i)) =
      (∑ i ∈ s, w i * avg μ S ell r i) - ∑ i ∈ s, w i * ell i := by
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    unfold f
    rw [(cross_avg hμ hr S ell i).2,mul_sub]
  have hself : (∑ i ∈ s, ∑ j ∈ s, w i * w j * energy (f i) (f j)) =
      ∑ i ∈ s, ∑ j ∈ s, w i * w j * TracePoisson.pairBlock (S i) (S j) r r := by
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    unfold f
    rw [(block_energy hr S i j).2]
  have hlow := TracePoisson.circle_energy s S w ell (fun _ => r) (fun _ _ => hr) hw hs hc
  rw [← hm] at hlow
  change gap (scale M μ) (LogMixture.mix s w f) + M^2 * energy μ μ ≤ _
  rw [gap,ha.2,hb.2,hab.2,hmix.2,hcross,hself]
  linarith

#print axioms finite_energy

def cut (S : ι → Finset ℂ) (ell : ι → ℝ) (r : ℝ) (i : ι) (x : ℂ) :=
  ell i + ∑ z ∈ S i, log (max r ‖x-z‖)

lemma cut_avg (hr : 0 < r) [IsProbabilityMeasure μ] (hμ : Integrable (fun x => ‖x‖) μ)
    (S : ι → Finset ℂ) (ell : ι → ℝ) (i : ι) :
    Integrable (cut S ell r i) μ ∧ (∫ x, cut S ell r i x ∂μ) = avg μ S ell r i := by
  let f := fun (z x : ℂ) => log (max r ‖x-z‖)
  have hf (z : ℂ) (_hz : z ∈ S i) : Integrable (f z) μ := by
    have hg := mixed_good μ hμ z hr
    unfold LogKernel.good at hg
    exact hg.integral_prod_left.congr (Eventually.of_forall
      (fun x => TraceCircleMeasure.potential x z hr))
  have hs := integrable_finsetSum _ hf
  refine ⟨(integrable_const _).add hs,?_⟩
  unfold cut
  change (∫ x, ell i + ∑ z ∈ S i, f z x ∂μ) = _
  rw [integral_add (integrable_const _) hs, integral_const,probReal_univ,one_smul,
    integral_finsetSum _ hf]
  rfl

/-- The integrated bound (7), for any sublist of the given regularized
minorant. The minorant only has to hold almost everywhere for the primal. -/
theorem finite_dual [IsProbabilityMeasure μ] (hμ : Integrable (fun x => ‖x‖) μ)
    (hr : 0 < r) {F : ℂ → ℝ} (hF : Integrable F μ)
    {b e : ℝ} {s t : Finset ι} (hst : t ⊆ s)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hpos : ∀ i ∈ s, 0 ≤ avg μ S ell r i)
    (hd : ∀ᵐ x ∂μ, b + ∑ i ∈ s, w i * cut S ell r i x ≤ F x + e) :
    (∑ i ∈ t, w i * avg μ S ell r i) ≤ (∫ x, F x ∂μ) - b + e := by
  let f := fun (i : ι) (x : ℂ) => w i * cut S ell r i x
  have hf (i : ι) (_hi : i ∈ s) : Integrable (f i) μ :=
    (cut_avg hr hμ S ell i).1.const_mul _
  have hi : Integrable (fun x => b + ∑ i ∈ s, f i x) μ :=
    (integrable_const _).add (integrable_finsetSum _ hf)
  have hj : Integrable (fun x => F x + e) μ := hF.add (integrable_const _)
  have hu := integral_mono_ae hi hj hd
  rw [integral_add (integrable_const _) (integrable_finsetSum s hf),integral_const,probReal_univ,
    one_smul,integral_finsetSum s hf,integral_add hF (integrable_const _),
    integral_const,probReal_univ,one_smul] at hu
  have he (i : ι) : (∫ x, f i x ∂μ) = w i * avg μ S ell r i := by
    unfold f
    rw [integral_const_mul,(cut_avg hr hμ S ell i).2]
  simp_rw [he] at hu
  have hlo : (∑ i ∈ t, w i * avg μ S ell r i) ≤ ∑ i ∈ s, w i * avg μ S ell r i :=
    sum_le_sum_of_subset_of_nonneg hst (fun i hi _ => mul_nonneg (hw i hi) (hpos i hi))
  linarith

/-- The truncated constraint always dominates its ordinary integral if
the target is atomless and that integral exists. -/
theorem avg_nonnegative [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (hμ : Integrable (fun x => ‖x‖) μ) (hr : 0 < r) (i : ι)
    (hi : Integrable (fun x => ell i + ∑ z ∈ S i, log ‖x-z‖) μ)
    (hp : 0 ≤ ∫ x, ell i + ∑ z ∈ S i, log ‖x-z‖ ∂μ) :
    0 ≤ avg μ S ell r i := by
  rw [← (cut_avg hr hμ S ell i).2]
  refine hp.trans (integral_mono_ae hi (cut_avg hr hμ S ell i).1 ?_)
  have hz : ∀ᵐ x ∂μ, x ∉ (S i : Set ℂ) := by
    rw [ae_iff]
    simpa using (S i).finite_toSet.measure_zero μ
  filter_upwards [hz] with x hx
  unfold cut
  apply add_le_add_right
  apply sum_le_sum
  intro z hz
  have hn : x ≠ z := fun he => hx (he ▸ hz)
  exact log_le_log (norm_pos_iff.mpr (sub_ne_zero.mpr hn)) (le_max_right _ _)

lemma sum_as_mix (Z : ι → FiniteMeasure ℂ) (t : Finset ι) (w : ι → ℝ)
    (hw : ∀ i ∉ t, w i = 0) :
    roots Z w = LogMixture.mix t w (fun i => (Z i : Measure ℂ)) := by
  ext s hs
  rw [roots,Measure.sum_apply _ hs,LogMixture.mix,Measure.finsetSum_apply]
  apply tsum_eq_sum
  intro i hi
  simp [hw i hi]

variable {a : ℕ → ι → ℝ} {β H : ι → ℝ} {C : ℝ}
variable (B : Budget a β (degree (centers S)) H C)
include B

theorem residual_finite_energy [IsProbabilityMeasure μ]
    (hμ : Integrable (fun x => ‖x‖) μ)
    (ht : Integrable (fun x => log (LogKernel.d x)) μ) (hg : good μ μ)
    (n : ℕ) (t : Finset ι) (hw : ∀ i ∉ t, rest a β n i = 0)
    (hs : ∀ i ∈ t, ∀ j ∈ t, i ≠ j → Disjoint (S i) (S j))
    (hc : ∀ i ∈ t, ∀ j ∈ t, TracePoisson.integralBlock (S i) (S j) (ell i) (ell j)) :
    RegularPair (scale (B.massAt n) μ) (smoothed S a β n) ∧
    gap (scale (B.massAt n) μ) (smoothed S a β n) + (B.massAt n)^2 * energy μ μ ≤
      2 * B.massAt n * (∑ i ∈ t, rest a β n i * avg μ S ell (radius a β n) i) +
      2 * time a β n * diagonalCost a β (centers S) n := by
  have hm : B.massAt n = ∑ i ∈ t, rest a β n i * ((S i).card:ℝ) := by
    rw [B.massAt_eq]
    simp_rw [centers_degree]
    exact tsum_eq_sum (fun i hi => by simp [hw i hi])
  have he := finite_energy t S ell (rest a β n) (radius_pos a β n) hμ ht hg
    (fun i _ => B.rest_nonneg n i) hs hc hm
  have hr : log (1/radius a β n) = 2 * time a β n := by
    rw [radius,one_div,log_inv,log_pow,cutoff,log_exp]
    push_cast
    ring
  have hd : (∑ i ∈ t, rest a β n i ^ 2 * ((S i).card:ℝ) * log (1/radius a β n)) =
      2 * time a β n * diagonalCost a β (centers S) n := by
    rw [hr, ← sum_mul,mul_comm (2 * time a β n),diagonalCost]
    simp_rw [centers_degree]
    rw [tsum_eq_sum (s:=t) (fun i hi => by simp [hw i hi])]
  rw [smoothed,sum_as_mix _ t _ hw,← hd]
  exact he

#print axioms finite_dual
#print axioms avg_nonnegative
#print axioms residual_finite_energy


/-- Only a pointwise complexity budget and a family of integrated upper
bounds are retained as hypotheses. Positivity, integrability, and the
actual energy estimate (8) for the circle measures are derived above. -/
theorem selected_decomposition [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (hμ : Integrable (fun x => ‖x‖) μ)
    (ht : Integrable (fun x => log (LogKernel.d x)) μ) (hg : good μ μ)
    (hE : 0 ≤ energy μ μ)
    {ρ : FiniteMeasure ℂ} (hρ : Tendsto B.whole atTop (𝓝 ρ))
    (A : ℕ → Finset ι) (ha : ∀ n i, i ∉ A n → a n i = 0)
    (hs : ∀ n, ∀ i ∈ A n, ∀ j ∈ A n, i ≠ j → Disjoint (S i) (S j))
    (hc : ∀ n, ∀ i ∈ A n, ∀ j ∈ A n, TracePoisson.integralBlock (S i) (S j) (ell i) (ell j))
    {δ : ℕ → ℝ} {L : ℝ} (hδ : Tendsto δ atTop (𝓝 0))
    (h7 : ∀ n, ∀ t ⊆ A n, (∑ i ∈ t, a n i * avg μ S ell (radius a β n) i) ≤
      δ n + L * cutoff a β n) :
    0 ≤ B.residualMass ρ ∧
    (ρ : Measure ℂ) = (Measure.sum fun i => ENNReal.ofReal (β i) •
      ∑ z ∈ S i, Measure.dirac z) + ENNReal.ofReal (B.residualMass ρ) • μ ∧
    B.residualMass ρ * energy μ μ = 0 := by
  let t (n : ℕ) := (A n).filter fun i => ¬ a n i ≤ 2 * β i
  let T (n : ℕ) := ∑ i ∈ t n, rest a β n i * avg μ S ell (radius a β n) i
  have hsub (n : ℕ) : t n ⊆ A n := filter_subset _ _
  have hw (n : ℕ) : ∀ i ∉ t n, rest a β n i = 0 := by
    intro i hi
    by_cases h : i ∈ A n
    · exact if_pos (by_contra fun hbad => hi (mem_filter.mpr ⟨h,hbad⟩))
    · simp [rest,ha n i h]
  have he (n : ℕ) := residual_finite_energy B hμ ht hg n (t n) (hw n)
    (fun i hi j hj => hs n i (hsub n hi) j (hsub n hj))
    (fun i hi j hj => hc n i (hsub n hi) j (hsub n hj))
  apply decomposition_circles B hρ μ hE (fun n => (he n).1) hδ
    (T:=T) (L:=L) _ (fun n => (he n).2)
  intro n
  apply le_trans _ (h7 n _ (hsub n))
  apply le_of_eq
  exact sum_congr rfl (fun i hi => by rw [rest,if_neg (mem_filter.mp hi).2])

/-- Theorem 2 from a pointwise regularized dual minorant. The selected
coefficients a come from an arbitrary sublist of the ambient coefficients W.
No condition (7), (8), regularity or convergence on auxiliary circles is assumed. -/
theorem regularized_decomposition [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (hμ : Integrable (fun x => ‖x‖) μ)
    (ht : Integrable (fun x => log (LogKernel.d x)) μ) (hg : good μ μ)
    (hE : 0 ≤ energy μ μ)
    {ρ : FiniteMeasure ℂ} (hρ : Tendsto B.whole atTop (𝓝 ρ))
    (A : ℕ → Finset ι) (W : ℕ → ι → ℝ)
    (ha : ∀ n i, a n i ≠ 0 → i ∈ A n ∧ a n i = W n i)
    (hw : ∀ n, ∀ i ∈ A n, 0 ≤ W n i)
    (hs : ∀ n, ∀ i ∈ A n, ∀ j ∈ A n, i ≠ j → Disjoint (S i) (S j))
    (hc : ∀ n, ∀ i ∈ A n, ∀ j ∈ A n, TracePoisson.integralBlock (S i) (S j) (ell i) (ell j))
    (hi : ∀ i, Integrable (fun x => ell i + ∑ z ∈ S i, log ‖x-z‖) μ)
    (hp : ∀ i, 0 ≤ ∫ x, ell i + ∑ z ∈ S i, log ‖x-z‖ ∂μ)
    {F : ℂ → ℝ} (hF : Integrable F μ) {b : ℕ → ℝ} {L : ℝ}
    (hb : Tendsto b atTop (𝓝 (∫ x, F x ∂μ)))
    (hd : ∀ n, ∀ᵐ x ∂μ, b n + ∑ i ∈ A n, W n i * cut S ell (radius a β n) i x ≤
      F x + L * cutoff a β n) :
    0 ≤ B.residualMass ρ ∧
    (ρ : Measure ℂ) = (Measure.sum fun i => ENNReal.ofReal (β i) •
      ∑ z ∈ S i, Measure.dirac z) + ENNReal.ofReal (B.residualMass ρ) • μ ∧
    B.residualMass ρ * energy μ μ = 0 := by
  have hn (n : ℕ) (i : ι) (hi' : i ∉ A n) : a n i = 0 :=
    by_contra fun h => hi' (ha n i h).1
  have he := hb.const_sub (∫ x, F x ∂μ)
  rw [sub_self] at he
  refine selected_decomposition B hμ ht hg hE hρ A hn hs hc he (L:=L) ?_
  intro n t hst
  have hnon (i : ι) (_hi : i ∈ A n) : 0 ≤ avg μ S ell (radius a β n) i :=
    avg_nonnegative hμ (radius_pos _ _ _) i (hi i) (hp i)
  refine le_trans ?_ (finite_dual hμ (radius_pos _ _ _) hF hst (hw n) hnon (hd n))
  refine sum_le_sum fun i hi' => mul_le_mul_of_nonneg_right ?_ (hnon i (hst hi'))
  by_cases h : a n i = 0
  · exact h.le.trans (hw n i (hst hi'))
  · exact (ha n i h).2.le

#print axioms selected_decomposition
#print axioms regularized_decomposition

end RootSplit.Circle

