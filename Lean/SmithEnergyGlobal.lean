import SmithEnergy

/-!
The weighted-determinant argument works even without compact support.
Its own upper estimate supplies finiteness of the supremum, and replacing
rows of a sufficiently near-maximal tuple loses just a factor of 3/2.
-/
noncomputable section
open MeasureTheory Real Matrix TraceConsequences Filter TraceEmbedding
open scoped Classical Topology ENNReal
namespace SmithEnergy
namespace Global

variable {n : ℕ} {μ : Measure ℝ} {F : Type*} [Fintype F]

/-- The polynomial tests alone, with the convention excluding mass at
roots. No support or first-moment assumptions occur here. -/
def LogTests (μ : Measure ℝ) : Prop :=
  IsProbabilityMeasure μ ∧ (∀ p : TraceRoots.P, p ≠ 0 →
    Integrable (fun x : ℝ => log ‖Polynomial.aeval (x:ℂ) p‖) μ ∧
    0 ≤ ∫ x : ℝ, log ‖Polynomial.aeval (x:ℂ) p‖ ∂μ) ∧ TraceTail.offRoots μ

lemma log_int (hm : LogTests μ) : Integrable a μ := by
  let p := Polynomial.X ^ 2 + (1 : Polynomial ℤ)
  have hp : p ≠ 0 := by
    intro he
    have h := congrArg (fun q : Polynomial ℤ => q.coeff 0) he
    simp [p] at h
  refine (hm.2.1 p hp).1.congr (Eventually.of_forall ?_)
  intro x
  have he : Polynomial.aeval (x:ℂ) p = ((x^2+1:ℝ) : ℂ) := by simp [p]
  dsimp only
  rw [he,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity : (0:ℝ)<x^2+1)]
  simp [a,LogKernel.d,add_comm]

lemma near_max (q : ℝ → ℝ)
    (hb : BddAbove (Set.range (fun u : Fin n → ℝ => |(weighted q u).det|))) :
    ∃ u : Fin n → ℝ, (weighted q u).det ≠ 0 ∧
    ∀ x : ℝ, ∀ i, |((weighted q u).updateRow i ((2/3:ℝ) • row n q x)).det| ≤
      |(weighted q u).det| := by
  let T := Set.range (fun u : Fin n → ℝ => |(weighted q u).det|)
  let v : Fin n → ℝ := fun i => i.val
  have hv : Function.Injective v := by intro i j he; unfold v at he; exact Fin.ext (by exact_mod_cast he)
  have hpos : 0 < sSup T := (abs_pos.mpr ((det_nonzero q v).mpr hv)).trans_le
    (le_csSup hb (Set.mem_range_self v))
  have hx : 2/3 * sSup T < sSup T := by linarith
  obtain ⟨_,⟨u,rfl⟩,hu⟩ := exists_lt_of_lt_csSup (Set.range_nonempty _) hx
  refine ⟨u,abs_pos.mp (by linarith),?_⟩
  intro x i
  have he : (weighted q u).updateRow i (row n q x) = weighted q (Function.update u i x) := by
    ext j k
    by_cases hji : j = i <;> simp [hji,weighted,Matrix.updateRow_apply]
  rw [Matrix.det_updateRow_smul,he,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2/3)]
  have hu' : |(weighted q (Function.update u i x)).det| ≤ sSup T :=
    le_csSup hb (Set.mem_range_self _)
  linarith

theorem det_lower_global (hm : LogTests μ) (hn : 0 < n)
    (q : ℝ → ℝ) (hi : Integrable q μ) (hz : (∫ x, q x ∂μ) = 0)
    (hb : BddAbove (Set.range (fun u : Fin n → ℝ => |(weighted q u).det|))) :
    ∃ u : Fin n → ℝ, Function.Injective u ∧
      -((n:ℝ)*log (2*n)) ≤ log |(weighted q u).det| := by
  have := hm.1
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  obtain ⟨u,hne,hmax⟩ := near_max q hb
  refine ⟨u,(det_nonzero q u).mp hne,?_⟩
  let r := (2*(n:ℝ))⁻¹
  have hr : 0 < r := by unfold r; positivity
  have hbound : r^n ≤ |(weighted q u).det| := by
    by_contra! h
    obtain ⟨z,hz',hvec⟩ := box _ hne hr h
    have hp := ipoly_ne hz'
    have hh : (fun x : ℝ => log ‖Polynomial.aeval (x:ℂ) (ipoly z)‖) ≤ᵐ[μ]
        (fun x => (n:ℝ) * q x + log (3/4)) := by
      filter_upwards [hm.2.2 _ hp] with x hroot
      have hx' := replacement _ _ _ hne (hmax x) hr.le hvec
      rw [dotProduct_smul, smul_eq_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2/3),
        ipoly_eq,show (n:ℝ)*r=1/2 by unfold r; field_simp] at hx'
      have hp' := norm_pos_iff.mpr hroot
      have hl := log_le_log (mul_pos (exp_pos _) hp')
        (show exp (-(n:ℝ) * q x) * ‖Polynomial.aeval (x:ℂ) (ipoly z)‖ ≤ 3/4 by linarith)
      rw [log_mul (exp_pos _).ne' hp'.ne',log_exp] at hl
      linarith
    have hle := ((hm.2.1 _ hp).2).trans (integral_mono_ae ((hm.2.1 _ hp).1)
      ((hi.const_mul (n:ℝ)).add (integrable_const _)) hh)
    simp only [Pi.add_apply] at hle
    rw [integral_add (hi.const_mul (n:ℝ)) (integrable_const _),integral_const_mul,
      hz,integral_const,probReal_univ,one_smul] at hle
    linarith [Real.log_neg (show (0:ℝ)<3/4 by norm_num) (by norm_num)]
  have hlog := log_le_log (pow_pos hr n) hbound
  rw [log_pow,show log r = -log (2*n) by unfold r; rw [log_inv]] at hlog
  linarith

theorem gram_mass_global (hm : LogTests μ)
    {a : ℝ → ℝ} (ha : Integrable a μ)
    {f : F → ℝ → ℝ} (hi : ∀ b, Integrable (f b) μ)
    (h : ∀ x y, x ≠ y → 2 * log |x-y| ≤ a x + a y - kernel f x y)
    (B : ℝ) (hd : ∀ x, kernel f x x ≤ a x + a x + B) :
    (∫ p : ℝ × ℝ, kernel f p.1 p.2 ∂μ.prod μ) ≤ 2 * ∫ x, a x ∂μ := by
  have := hm.1
  rw [mass_eq _ hi,← sub_nonneg]
  apply small_error _ B
  intro n hn
  obtain ⟨hc,hz⟩ := center_prop ha hi
  let q := center μ a f
  let M := ((n:ℝ)^2 * (2 * (∫ x, a x ∂μ) - mass μ f) + n * B) / 4
  have hb : BddAbove (Set.range (fun u : Fin n → ℝ => |(weighted q u).det|)) := by
    refine ⟨exp M,?_⟩
    rintro _ ⟨u,rfl⟩
    by_cases hu : Function.Injective u
    · have hp := abs_pos.mpr ((det_nonzero q u).mpr hu)
      exact (Real.log_le_iff_le_exp hp).mp (by
        unfold M q
        linarith [upper μ a f h B hd hu])
    have hz' : (weighted q u).det = 0 := not_ne_iff.mp (mt (det_nonzero q u).mp hu)
    dsimp only
    rw [hz',abs_zero]
    exact (exp_pos _).le
  obtain ⟨u,hinj,hlo⟩ := det_lower_global hm hn _ hc hz hb

  linarith [upper μ a f h B hd hinj]

theorem trunc_le_global (N : ℕ) {μ : Measure ℝ} (hm : LogTests μ) :
    (∫ p, trunc N p ∂μ.prod μ) ≤ 2 * ∫ x, a x ∂μ := by
  have := hm.1
  have hh (x y : ℝ) (h : x ≠ y) : 2 * log |x-y| ≤ a x + a y - kernel (@feature N) x y := by
    have he := (trunc_mono (x,y)).ge_of_tendsto (trunc_limit h) N
    rw [feature_eq]
    simp only [L] at he
    linarith
  have g := gram_mass_global hm (log_int hm) (feature_int μ) hh _ (feature_diag N)
  simpa only [feature_eq] using g

lemma G_bound_global (hm : LogTests μ) :
    (∫⁻ p, G p ∂μ.prod μ) ≤ ENNReal.ofReal (2*∫ x, a x ∂μ) := by
  have := hm.1
  unfold G
  rw [lintegral_iSup' (f := fun n p => ENNReal.ofReal (trunc n p))
    (fun n => (meas_trunc n).ennreal_ofReal.aemeasurable)
    (Eventually.of_forall (fun p n m h => ENNReal.ofReal_le_ofReal (trunc_mono p h)))]
  refine iSup_le (fun n => ?_)
  rw [← ofReal_integral_eq_lintegral_ofReal (trunc_int μ n)
    (Eventually.of_forall (trunc_nonneg n))]
  exact ENNReal.ofReal_le_ofReal (trunc_le_global n hm)

lemma diffuse_global (hm : LogTests μ) : NullSingletonClass μ := by
  have := hm.1
  have hl := ae_lt_top meas_G (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (G_bound_global hm))
  constructor
  intro x
  have ht : μ.prod μ {(x,x)} = 0 := by
    refine measure_mono_null ?_ (ae_iff.mp hl)
    intro p hp
    obtain rfl := Set.mem_singleton_iff.mp hp
    simp [infinite_diag]
  rw [← Set.singleton_prod_singleton,Measure.prod_prod] at ht
  exact (mul_eq_zero.mp ht).elim id id

lemma L_bound_global (hm : LogTests μ) :
    Integrable L (μ.prod μ) ∧ (∫ p, L p ∂μ.prod μ) ≤ 2 * ∫ x, a x ∂μ := by
  have hL : Measurable L := by
    have ha := cont_a
    unfold L
    fun_prop
  have hi := (lintegral_mono bound_L).trans (G_bound_global hm)
  have hp : 0 ≤ᵐ[μ.prod μ] L := Eventually.of_forall L_nonneg
  have hL' : Integrable L (μ.prod μ) :=
    ⟨hL.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal hp).mpr
      (lt_of_le_of_lt hi ENNReal.ofReal_lt_top)⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hL' hp] at hi
  exact ⟨hL',(ENNReal.ofReal_le_ofReal_iff
    (mul_nonneg (by norm_num) (integral_nonneg a_nonneg))).mp hi⟩

/-- The energy theorem with no support or moment bound. -/
theorem log_energy_bound (hm : LogTests μ) :
    NullSingletonClass μ ∧ TraceGood.finiteLog μ ∧ 0 ≤ TraceEmbedding.energy μ := by
  have := hm.1
  obtain ⟨hl,he⟩ := L_bound_global hm
  have h₁ := (log_int hm).comp_fst μ
  have h₂ := (log_int hm).comp_snd μ
  have h₃ : TraceGood.finiteLog μ := by
    have hi := (((h₁.add h₂).sub hl).div_const (2:ℝ))
    refine hi.congr (Eventually.of_forall ?_)
    intro p
    simp only [Pi.sub_apply,Pi.add_apply,L]
    ring
  refine ⟨diffuse_global hm,h₃,?_⟩
  unfold L at he
  unfold TraceGood.finiteLog at h₃
  rw [integral_sub (by exact h₁.add h₂) (h₃.const_mul 2),integral_const_mul,
    integral_add h₁ h₂,integral_fun_fst a,integral_fun_snd a,
    probReal_univ,one_smul] at he
  unfold TraceEmbedding.energy
  linarith

theorem energy_bound (hm : admissible μ) :
    NullSingletonClass μ ∧ TraceGood.finiteLog μ ∧ 0 ≤ TraceEmbedding.energy μ :=
  log_energy_bound ⟨hm.1,fun p hp => ⟨hm.2.1.finite p hp,hm.2.1.lower p hp⟩,hm.2.2⟩

theorem gap {L δ : ℝ} {μ ν : Measure ℝ} (h : TraceRate.SharpAt L)
    (hm : admissible μ) (hn : admissible ν)
    (hδ : 0 < δ) (hsmall : δ ≤ TraceRate.δ₀)
    (he : TraceRate.mean μ ≤ L+δ) (hf : TraceRate.mean ν ≤ L+δ) :
    LogKernel.gap (emb μ) (emb ν) ≤ 4*(TraceRate.constant (L+1) / log (log (1/δ))) := by
  have := hm.1
  have := hn.1
  obtain ⟨ha,hi,hs⟩ := energy_bound hm
  obtain ⟨hb,hj,ht⟩ := energy_bound hn
  exact TraceStability.gap_bound h ⟨hm.2.1,hi,hs⟩ ⟨hn.2.1,hj,ht⟩ hδ hsmall he hf

#print axioms near_max
#print axioms det_lower_global
#print axioms gram_mass_global
#print axioms log_energy_bound
#print axioms energy_bound
#print axioms gap
end Global
end SmithEnergy
