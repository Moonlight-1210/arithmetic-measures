import TraceClosure

/-!
Real probabilities of finite first moment and integrable logarithmic
kernel. No sign or integer-test condition on the measure is needed for
negative definiteness. The circle estimates retain a free height shift.
-/
noncomputable section
open MeasureTheory Filter Real Finset TraceRoots TraceBridge TraceChain TracePoisson
open TraceEmbedding TraceClosure
open scoped Classical
namespace ChebNegative

variable {μ : Measure ℝ} {A B : Finset P} {w Y : P → ℝ} {E H : ℝ}

lemma first_int (hfirst : Integrable (fun x : ℝ => x) μ) :
    Integrable (fun x => ‖x‖) (emb μ) := by
  rw [emb,integrable_map_measure continuous_norm.measurable.aestronglyMeasurable
    Complex.measurable_ofReal.aemeasurable]
  simp only [Function.comp_def,Complex.norm_real]
  exact hfirst.norm

lemma tail_int (hfirst : Integrable (fun x : ℝ => x) μ) :
    Integrable (fun x => log (LogKernel.d x)) (emb μ) := by
  have hh : Measurable (fun x => log (LogKernel.d x)) := by unfold LogKernel.d; fun_prop
  refine ((first_int hfirst).const_mul 2).mono' hh.aestronglyMeasurable ?_
  refine Eventually.of_forall fun x => ?_
  have hu : 1 ≤ LogKernel.d x := le_add_of_nonneg_right (sq_nonneg _)
  have h₁ : LogKernel.d x ≤ (1+‖x‖)^2 := by unfold LogKernel.d; linarith [norm_nonneg x]
  have h₂ := Real.log_le_log (LogKernel.dp x) h₁
  rw [Real.log_pow] at h₂
  push_cast at h₂
  rw [Real.norm_eq_abs,abs_of_nonneg (Real.log_nonneg hu)]
  linarith [Real.log_le_sub_one_of_pos (show 0 < 1+‖x‖ by positivity)]

variable [IsProbabilityMeasure μ]

lemma circle_int (hfirst : Integrable (fun x : ℝ => x) μ) (z : ℂ) {r : ℝ} (hr : 0 < r) :
    Integrable (fun x : ℝ => log (max r ‖(x:ℂ)-z‖)) μ := by
  have hg := TraceCircleMeasure.mixed_good (emb μ) (first_int hfirst) z hr
  unfold LogKernel.good at hg
  have hj := hg.integral_prod_left
  have hf : Integrable (fun u : ℂ => log (max r ‖u-z‖)) (emb μ) :=
    hj.congr (Eventually.of_forall (fun u => TraceCircleMeasure.potential u z hr))
  have hh : Measurable (fun u : ℂ => log (max r ‖u-z‖)) := by fun_prop
  rw [emb,integrable_map_measure hh.aestronglyMeasurable
    Complex.measurable_ofReal.aemeasurable] at hf
  exact hf

lemma mixed_sum (hfirst : Integrable (fun x : ℝ => x) μ) (p : P) {y : ℝ} (hy : 0 < y) :
    (∑ z ∈ rootsOf p, LogKernel.energy (emb μ) (TraceCircleMeasure.ω z (y^2))) =
      TraceBridge.average μ p y - logLead p := by
  let f (z : ℂ) (x : ℝ) := log (max (y^2) ‖(x:ℂ)-z‖)
  have hr : 0 < y^2 := by positivity
  have hf (z : ℂ) (_ : z ∈ rootsOf p) : Integrable (f z) μ := circle_int hfirst z hr
  have he (z : ℂ) : LogKernel.energy (emb μ) (TraceCircleMeasure.ω z (y^2)) =
      ∫ x : ℝ, f z x ∂μ := by
    rw [TraceCircleMeasure.mixed_energy (emb μ) (first_int hfirst) z hr,
      emb,integral_map Complex.measurable_ofReal.aemeasurable
      (show Measurable (fun u : ℂ => log (max (y^2) ‖u-z‖)) by fun_prop).aestronglyMeasurable]
  simp_rw [he]
  change _ = (∫ x, logLead p + ∑ z ∈ rootsOf p, f z x ∂μ) - logLead p
  rw [integral_add (integrable_const _) (integrable_finsetSum _ hf),integral_const,
    probReal_univ,one_smul,integral_finsetSum _ hf]
  ring

lemma cut_integrable (hfirst : Integrable (fun x : ℝ => x) μ) (p : P) {y : ℝ} (hy : 0 < y) :
    Integrable (fun x : ℝ => TraceRoots.truncated p x y) μ :=
  (integrable_const (μ:=μ) (logLead p)).add (integrable_finsetSum (rootsOf p)
    (f:=fun z (x : ℝ) => log (max (y^2) ‖(x:ℂ)-z‖)) fun z _ =>
      circle_int hfirst z (by positivity))

lemma cross (hfirst : Integrable (fun x : ℝ => x) μ) (p : P) {y : ℝ} (hy : 0 < y) :
    LogKernel.good (emb μ) (row p y) ∧
    LogKernel.energy (emb μ) (row p y) = average μ p y - logLead p := by
  have h := LogMixture.right (ν:=emb μ) (s:=rootsOf p) (w:=fun _ => 1)
    (f:=fun w => TraceCircleMeasure.ω w (y^2)) (fun _ _ => zero_le_one) (fun _ _ => by infer_instance)
    (fun w _ => TraceCircleMeasure.mixed_good _ (first_int hfirst) w (by positivity))
  refine ⟨h.1,h.2.trans ?_⟩
  simp only [one_mul]
  exact mixed_sum hfirst p hy

variable [NullSingletonClass μ]

theorem negative (hi : TraceGood.finiteLog μ) (hfirst : Integrable (fun x : ℝ => x) μ)
    (hd : ∀ p ∈ A, (p.aroots ℂ).Nodup) :
    NegativeFamily μ (TraceEmbedding.energy μ) A := by
  intro B hb w Y hw hy
  let f := fun p => row p (Y p)
  have hmass : TraceBridge.mass B w = ∑ p ∈ B, w p * (f p).real Set.univ := by
    apply sum_congr rfl
    intro p hp
    rw [show f p = row p (Y p) from rfl,row_mass (hd p (hb hp))]
  have h := LogMixture.weighted (emb μ) (tail_int hfirst) (emb_good hi) hw
    (f:=f) (fun _ _ => by unfold f; infer_instance)
    (fun p hp => row_null p (hy p hp)) (fun p _ => row_tail p _)
    (fun p hp => (cross hfirst p (hy p hp)).1)
    (fun p hp q hq => (block p q (hy p hp) (hy q hq)).1) hmass
  have hc : (∑ i ∈ B, w i * LogKernel.energy (emb μ) (f i)) =
      mixed μ B w Y - ∑ p ∈ B, w p * logLead p := by
    unfold mixed
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun p hp => ?_
    unfold f
    rw [(cross hfirst p (hy p hp)).2,mul_sub]
  have hs : (∑ i ∈ B, ∑ j ∈ B, w i * w j * LogKernel.energy (f i) (f j)) =
      ∑ i ∈ B, ∑ j ∈ B, w i * w j *
        pairBlock (rootsOf i) (rootsOf j) ((Y i)^2) ((Y j)^2) := by
    refine sum_congr rfl fun i hi' => sum_congr rfl fun j hj => ?_
    unfold f
    rw [(block i j (hy i hi') (hy j hj)).2]
  rw [hc,hs,emb_energy] at h
  exact h

omit [IsProbabilityMeasure μ] [NullSingletonClass μ] in
theorem circle_bound (hn : ∀ p ∈ A, p ≠ 0) (hd : ∀ p ∈ A, (p.aroots ℂ).Nodup)
    (hs : Separated A) (hb : B ⊆ A)
    (hw : ∀ p ∈ B, 0 ≤ w p) (hy : ∀ p ∈ B, 0 < Y p)
    (hneg : Negative μ E B w Y) :
    (E + 2*H) * (mass B w)^2 ≤ 2*mass B w*(mixed μ B w Y + H * mass B w) +
      (∑ p ∈ B, (w p)^2 * (p.natDegree:ℝ) * log (1/(Y p)^2)) := by
  have hh := algebraic_circle_energy B w (fun p => (Y p)^2)
    (fun p hp => pow_pos (hy p hp) _) hw (fun p hp => hn p (hb hp))
    (fun p hp => hd p (hb hp)) (fun p hp q hq => hs p (hb hp) q (hb hq))
  unfold Negative mass at hneg
  unfold mass
  linarith

omit [IsProbabilityMeasure μ] [NullSingletonClass μ] in
theorem circle_cost (hn : ∀ p ∈ A, p ≠ 0) (hd : ∀ p ∈ A, (p.aroots ℂ).Nodup)
    (hs : Separated A) (hb : B ⊆ A)
    (hw : ∀ p ∈ B, 0 ≤ w p) (hy : ∀ p ∈ B, 0 < Y p)
    (hneg : Negative μ E B w Y) {U V : ℝ} (hu : mixed μ B w Y + H * mass B w ≤ U)
    (hv : (∑ p ∈ B, (w p)^2 * (p.natDegree:ℝ) * log (1/(Y p)^2)) ≤ V * mass B w)
    (hpos : 0 ≤ 2*U + V) :
    mass B w * (E + 2*H) ≤ 2*U + V := by
  have hh := circle_bound (H:=H) hn hd hs hb hw hy hneg
  have hfirst : 0 ≤ mass B w := Finset.sum_nonneg fun p hp =>
    mul_nonneg (hw p hp) (Nat.cast_nonneg _)
  rcases hfirst.eq_or_lt with h|h
  · rw [← h,zero_mul]
    exact hpos
  apply le_of_mul_le_mul_left _ h
  linarith [mul_le_mul_of_nonneg_left hu (show 0 ≤ 2*mass B w by positivity)]

#print axioms cut_integrable
#print axioms negative
#print axioms circle_bound
#print axioms circle_cost
end ChebNegative

