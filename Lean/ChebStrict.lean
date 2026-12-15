import ChebCertificate
import ChebValue
/-!
Strictness of the finite polynomial inequalities and degree escape.

An atomless dual certificate excludes equality for every nonconstant
polynomial. Fixed degree and a uniform interval norm bound then leave
only finitely many integer polynomials. The latter assertion uses an
arcsine bound on one coefficient at a time and induction by subtraction.
-/
noncomputable section
open Real MeasureTheory Polynomial Filter TraceRoots ChebProduct ChebValue
open scoped Classical Topology
namespace ChebStrict

variable {K : Set ℝ} {H : ℝ} {p : P} {a b M : ℝ} {D : ℕ}

lemma diffuse {μ : Measure ℝ} (ht : ChebEnergy.Tests μ H) : NullSingletonClass μ := by
  apply ChebEnergy.diffuse_global (le_max_right H 0)
  refine ⟨ht.1,fun q hq => ⟨(ht.2.1 q hq).1,?_⟩,ht.2.2⟩
  exact (mul_le_mul_of_nonneg_right (neg_le_neg (le_max_left _ _))
    (Nat.cast_nonneg _)).trans (ht.2.1 q hq).2

lemma finite_level (hd : 0 < p.natDegree) (t : ℝ) :
    {x : ℝ | ‖aeval (x:ℂ) p‖ = t}.Finite := by
  let q := p.map (algebraMap ℤ ℝ)
  have hq : q.natDegree = p.natDegree :=
    natDegree_map_eq_of_injective (FaithfulSMul.algebraMap_injective ℤ ℝ) _
  have hf (c : ℝ) : {x : ℝ | q.eval x = c}.Finite := by
    have hn : q - C c ≠ 0 := by
      intro he
      rw [sub_eq_zero.mp he,natDegree_C] at hq
      exact hd.ne hq
    apply (Polynomial.finite_setOfPred_isRoot hn).subset
    intro x hx
    change (q - C c).IsRoot x
    rw [IsRoot.def, eval_sub,eval_C]
    exact sub_eq_zero.mpr hx
  apply ((hf t).union (hf (-t))).subset
  intro x hx
  have he : aeval (x:ℂ) p = ((q.eval x : ℝ) : ℂ) := by
    rw [show q.eval x = aeval x p from eval_map_algebraMap _ _]
    exact aeval_algebraMap_apply ℂ x p
  change ‖aeval (x:ℂ) p‖ = t at hx
  rw [he,Complex.norm_real,Real.norm_eq_abs] at hx
  exact eq_or_eq_neg_of_abs_eq hx

/-- No nonconstant polynomial attains the bound on a feasible compact set. -/
theorem strict (hk : IsCompact K) (h : Lower K H) (hd : 0 < p.natDegree) :
    ∃ x ∈ K, exp (-H*p.natDegree) < ‖aeval (x:ℂ) p‖ := by
  have hp : p ≠ 0 := fun he => by simp [he] at hd
  obtain ⟨ν,hν⟩ := ChebDual.certificate hk h
  let μ := (ν : Measure K).map Subtype.val
  have ht : ChebEnergy.Tests μ H := ChebCertificate.push hν
  have := ht.1
  have := diffuse ht
  have hs : ∀ᵐ x ∂μ, x ∈ K :=
    (ae_map_iff measurable_subtype_coe.aemeasurable hk.measurableSet).mpr
      (Eventually.of_forall fun x : K => x.property)
  let t := -H*(p.natDegree : ℝ)
  have hf : ∀ᵐ x : ℝ ∂μ, ‖aeval (x:ℂ) p‖ ≠ exp t := by
    rw [ae_iff]
    simpa only [ne_eq,not_not] using (finite_level hd (exp t)).measure_zero μ
  by_contra! hbad
  let f (x : ℝ) := log ‖aeval (x:ℂ) p‖
  have he : ∀ᵐ x ∂μ, f x < t := by
    filter_upwards [hs,hf,ht.2.2 p hp] with x hx hne hr
    have hu := log_lt_log (norm_pos_iff.mpr hr) (lt_of_le_of_ne (hbad x hx) hne)
    rwa [log_exp] at hu
  obtain ⟨hi,hl⟩ := ht.2.1 p hp
  have hn : 0 ≤ᵐ[μ] (fun x => t - f x) := he.mono fun _ hx => sub_nonneg.mpr hx.le
  have hz : (∫ x, t - f x ∂μ) = 0 := by
    apply le_antisymm _ (integral_nonneg_of_ae hn)
    rw [integral_sub (integrable_const _) (show Integrable f μ from hi),integral_const,
      probReal_univ,one_smul]
    exact sub_nonpos.mpr hl
  have heq := (integral_eq_zero_iff_of_nonneg_ae hn ((integrable_const _).sub hi)).mp hz
  obtain ⟨x,hx,h0⟩ := (he.and heq).exists
  exact (sub_pos.mpr hx).ne' h0

theorem strict_interval (hab : a < b) (hd : 0 < p.natDegree) :
    ∃ x ∈ Set.Icc a b, exp (-value (Set.Icc a b)*p.natDegree) < ‖aeval (x:ℂ) p‖ :=
  strict isCompact_Icc (interval_min hab).1 hd

def family (K : Set ℝ) (D : ℕ) (M : ℝ) :=
  {p : P | p.natDegree ≤ D ∧ ∀ x ∈ K, ‖aeval (x:ℂ) p‖ ≤ M}

/-- Bound the coefficient at the degree cutoff, including the case it vanishes. -/
lemma coeff_bound (hab : a < b) (hp : p ∈ family (Set.Icc a b) D M) :
    |(p.coeff D : ℝ)| ≤ exp (log M - D * log ((b-a)/4)) := by
  by_cases hn : p.coeff D = 0
  · rw [hn,Int.cast_zero,abs_zero]
    exact (exp_pos _).le
  have hp' : p ≠ 0 := fun he => hn (by simp [he])
  have hd : p.natDegree = D :=
    le_antisymm hp.1 (le_of_not_gt fun h => hn (coeff_eq_zero_of_natDegree_lt h))
  obtain ⟨y,hy,he,hl⟩ := affine_lower a ((b-a)/4) (by linarith) p hp'
  rw [show a+4*((b-a)/4)=b by ring] at hy
  have hu := log_le_log (norm_pos_iff.mpr he) (hp.2 y hy)
  rw [← hd,coeff_natDegree,← Complex.norm_intCast]
  have ht : logLead p ≤ log M - p.natDegree*log ((b-a)/4) := by linarith
  have hv := exp_le_exp.mpr ht
  rw [logLead,exp_log (norm_pos_iff.mpr (lc_ne hp'))] at hv
  exact hv

lemma finite_coeff (hab : a < b) (D : ℕ) (M : ℝ) :
    ((fun p : P => p.coeff D) '' family (Set.Icc a b) D M).Finite := by
  obtain ⟨N,hN⟩ := exists_nat_gt (exp (log M - D * log ((b-a)/4)))
  apply (Set.finite_Icc (-(N:ℤ)) (N:ℤ)).subset
  rintro _ ⟨p,hp,rfl⟩
  have hs := abs_le.mp ((coeff_bound hab hp).trans hN.le)
  exact ⟨by exact_mod_cast hs.1,by exact_mod_cast hs.2⟩

theorem finite_family (hab : a < b) (D : ℕ) (M : ℝ) :
    (family (Set.Icc a b) D M).Finite := by
  induction D generalizing M with
  | zero =>
    apply (finite_coeff hab 0 M).of_finite_image
    intro p hp q hq he
    change p.coeff 0 = q.coeff 0 at he
    exact (eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hp.1)).trans
      ((congrArg C he).trans (eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hq.1)).symm)
  | succ d ih =>
    apply Set.Finite.of_finite_fibers (fun p : P => p.coeff (d+1)) (finite_coeff hab _ M)
    rintro _ ⟨q,hq,rfl⟩
    apply ((ih (M+M)).image (fun u => u+q)).subset
    rintro p ⟨hp,he⟩
    refine ⟨p-q,⟨?_,?_⟩,sub_add_cancel p q⟩
    · rw [natDegree_le_iff_coeff_eq_zero]
      intro n hn
      rcases (Nat.succ_le_of_lt hn).eq_or_lt with he' | hlt
      · subst n
        rw [coeff_sub]
        exact sub_eq_zero.mpr he
      exact coeff_eq_zero_of_natDegree_lt
        (((natDegree_sub_le p q).trans (max_le hp.1 hq.1)).trans_lt hlt)
    intro x hx
    rw [map_sub]
    exact (norm_sub_le _ _).trans (add_le_add (hp.2 x hx) (hq.2 x hx))

/-- Uniform strictness over every bounded-degree family near the threshold. -/
theorem neighborhood (hab : a < b) (D : ℕ) :
    ∀ᶠ T in 𝓝 (value (Set.Icc a b)), ∀ p : P, 0 < p.natDegree → p.natDegree ≤ D →
      ∃ x ∈ Set.Icc a b, exp (-T*p.natDegree) < ‖aeval (x:ℂ) p‖ := by
  let L := value (Set.Icc a b)
  let M := exp ((1+|L|)*D)
  let S := family (Set.Icc a b) D M
  have he : ∀ᶠ T in 𝓝 L, ∀ p ∈ S, 0 < p.natDegree →
      ∃ x ∈ Set.Icc a b, exp (-T*p.natDegree) < ‖aeval (x:ℂ) p‖ := by
    apply (eventually_all_finite (finite_family hab D M)).mpr
    intro p _
    by_cases hd : 0 < p.natDegree
    · obtain ⟨x,hx,hp⟩ := strict_interval hab hd
      have hc : Continuous (fun T : ℝ => exp (-T*p.natDegree)) := by fun_prop
      filter_upwards [(hc.tendsto L).eventually_lt_const hp] with T ht
      exact fun _ => ⟨x,hx,ht⟩
    exact Eventually.of_forall fun _ h => False.elim (hd h)
  have hl : ∀ᶠ T in 𝓝 L, L-1 < T := lt_mem_nhds (by linarith)
  filter_upwards [he,hl] with T ht hlow
  intro p hd hD
  by_contra! hx
  have hp : p ∈ S := by
    refine ⟨hD,fun x h => (hx x h).trans (exp_le_exp.mpr ?_)⟩
    have h₁ : -T ≤ 1+|L| := by linarith [neg_le_abs L]
    exact (mul_le_mul_of_nonneg_right h₁ (Nat.cast_nonneg _)).trans
      (mul_le_mul_of_nonneg_left (by exact_mod_cast hD) (by positivity))
  obtain ⟨x,hx',hh⟩ := ht p hp hd
  exact hh.not_ge (hx x hx')

theorem degree_gap (hab : a < b) (D : ℕ) :
    ∃ T < value (Set.Icc a b), ∀ p : P, 0 < p.natDegree → p.natDegree ≤ D →
      ∃ x ∈ Set.Icc a b, exp (-T*p.natDegree) < ‖aeval (x:ℂ) p‖ := by
  obtain ⟨T,hT,h⟩ := (((neighborhood hab D).filter_mono
    (show 𝓝[<] (value (Set.Icc a b)) ≤ 𝓝 _ from nhdsWithin_le_nhds)).and
      eventually_mem_nhdsWithin).exists
  exact ⟨T,h,hT⟩

/-- A sequence, or more generally a net, whose normalized logarithmic
bounds approach the Chebyshev threshold must escape to infinite degree. -/
theorem degree_tendsto {ι : Type*} {l : Filter ι} {q : ι → P} {T : ι → ℝ}
    (hab : a < b) (ht : Tendsto T l (𝓝 (value (Set.Icc a b))))
    (hd : ∀ᶠ n in l, 0 < (q n).natDegree)
    (hu : ∀ᶠ n in l, ∀ x ∈ Set.Icc a b,
      ‖aeval (x:ℂ) (q n)‖ ≤ exp (-(T n)*(q n).natDegree)) :
    Tendsto (fun n => (q n).natDegree) l atTop := by
  apply tendsto_atTop.mpr
  intro D
  filter_upwards [ht.eventually (neighborhood hab D),hd,hu] with n hn hp hsup
  by_contra! h
  obtain ⟨x,hx,he⟩ := hn (q n) hp h.le
  exact he.not_ge (hsup x hx)

#print axioms degree_gap
#print axioms degree_tendsto
#print axioms strict
#print axioms finite_family
end ChebStrict
end
