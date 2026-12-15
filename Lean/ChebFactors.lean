import ChebStrict
import TraceOsc
import Mathlib.Analysis.Calculus.Deriv.Inverse
/-!
A finite fixed list cannot be extremal, even with arbitrary nonnegative
real weights. The logarithmic derivative has nonzero real part far to
the right of the list, and therefore only finitely many real zeros.
This excludes equality almost everywhere for an atomless certificate.
-/
noncomputable section
open Real MeasureTheory Polynomial Filter TraceRoots ChebProduct ChebValue TraceMajorant
open scoped Classical Topology
namespace ChebFactors

variable {A : Finset P} {w : P → ℝ} {x : ℝ}

def field (A : Finset P) (w : P → ℝ) (x : ℝ) :=
  ∑ p ∈ A, w p * log ‖aeval (x:ℂ) p‖

def mass (A : Finset P) (w : P → ℝ) := ∑ p ∈ A, w p * p.natDegree

lemma diff (w : P → ℝ) (hr : regular A x) : DifferentiableAt ℝ (field A w) x := by
  unfold field
  apply DifferentiableAt.fun_sum
  intro p hp
  have he : (TraceChain.Q p).eval x ≠ 0 := by
    intro h
    exact hr p hp (by rw [← TraceOsc.cast_eval,h,Complex.ofReal_zero])
  simp only [TraceChain.real_aeval,Real.log_abs]
  exact ((((TraceChain.Q p).hasDerivAt x).log he).const_mul (w p)).differentiableAt

lemma remainder_pos {s : Multiset ℂ} (hx : ∀ z ∈ s, z.re < x) :
    0 ≤ (s.map (fun z => 1 / ((x:ℂ)-z))).sum.re ∧
    (0 < s.card → 0 < (s.map (fun z => 1 / ((x:ℂ)-z))).sum.re) := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons z s ih =>
    have hz := hx z (Multiset.mem_cons_self _ _)
    have ht := ih (fun t h => hx t (Multiset.mem_cons_of_mem h))
    have hv : 0 < ((x:ℂ)-z).re := by simpa using sub_pos.mpr hz
    have hn : (x:ℂ)-z ≠ 0 := by
      intro he
      simp [he] at hv
    have hu : 0 < (1 / ((x:ℂ)-z)).re := by
      rw [one_div,Complex.inv_re]
      exact div_pos hv (Complex.normSq_pos.mpr hn)
    rw [Multiset.map_cons,Multiset.sum_cons,Complex.add_re]
    exact ⟨add_nonneg hu.le ht.1,fun _ => add_pos_of_pos_of_nonneg hu ht.1⟩

lemma sample (hd : ∀ p ∈ A, 0 < p.natDegree) (hw : ∀ p ∈ A, 0 ≤ w p)
    (hm : 0 < mass A w) : ∃ x : ℝ, regular A x ∧ TraceOsc.G A w x ≠ 1 := by
  have hs : ∀ᶠ y : ℝ in atTop, ∀ p ∈ A, ∀ z ∈ rootsOf p, z.re < y :=
    (eventually_all_finset A).mpr fun p _ => (eventually_all_finset _).mpr
      fun z _ => eventually_gt_atTop _
  obtain ⟨y,hy⟩ := hs.exists
  have hr : regular A y := by
    intro p hp he
    have hn : p ≠ 0 := by
      intro h
      have h' := hd p hp
      simp [h] at h'
    have hz : (y:ℂ) ∈ rootsOf p := by
      rw [rootsOf,Multiset.mem_toFinset]
      exact mem_aroots.mpr ⟨hn,he⟩
    exact lt_irrefl y (hy p hp _ hz)
  have hl (p : P) (hp : p ∈ A) : 0 < (TraceOsc.L p y).re := by
    have hn : eval (y:ℂ) (p.map (algebraMap ℤ ℂ)) ≠ 0 := by
      rw [eval_map_algebraMap]
      exact hr p hp
    have he := (IsAlgClosed.splits _).eval_derivative_div_eval_of_ne_zero hn
    rw [derivative_map,eval_map_algebraMap,eval_map_algebraMap,← aroots_def] at he
    rw [TraceOsc.L,he]
    apply (remainder_pos (s:=p.aroots ℂ) (x:=y) (fun z hz =>
      hy p hp z (by simpa [rootsOf] using hz))).2
    rw [TraceExceptions.roots_card]
    exact hd p hp
  have hu : 0 < (∑ p ∈ A, (w p:ℂ) * TraceOsc.L p y).re := by
    simp only [Complex.re_sum,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    apply Finset.sum_pos' (fun p hp => mul_nonneg (hw p hp) (hl p hp).le)
    unfold mass at hm
    obtain ⟨p,hp,hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm.ne'
    exact ⟨p,hp,mul_pos ((hw p hp).lt_of_ne (mul_ne_zero_iff.mp hne).1.symm) (hl p hp)⟩
  refine ⟨y,hr,fun he => ?_⟩
  have hz := sub_eq_self.mp he
  simp [hz] at hu

lemma finite_critical (hd : ∀ p ∈ A, 0 < p.natDegree) (hw : ∀ p ∈ A, 0 ≤ w p)
    (hm : 0 < mass A w) :
    {x : ℝ | regular A x ∧ deriv (field A w) x = 0}.Finite := by
  let M := ∏ p ∈ A, p.map (algebraMap ℤ ℂ)
  obtain ⟨N,_,hN⟩ := TraceOsc.numerator A w
  have he (z : ℂ) (hz : regular A z) :
      eval z (N-M) = (TraceOsc.G A w z - 1) * ∏ p ∈ A, aeval z p := by
    simp only [M,eval_sub,hN z hz,eval_prod,eval_map_algebraMap,sub_mul,one_mul]
  have hn : N-M ≠ 0 := by
    obtain ⟨y,hy,hg⟩ := sample hd hw hm
    intro h
    have hu := he y hy
    rw [h,eval_zero] at hu
    exact (mul_ne_zero (sub_ne_zero.mpr hg) (Finset.prod_ne_zero_iff.mpr hy)) hu.symm
  apply ((finite_setOfPred_isRoot hn).preimage Complex.ofReal_injective.injOn).subset
  rintro x ⟨hx,hu⟩
  have hg := ((hasDerivAt_id' x).fun_sub (diff w hx).hasDerivAt).deriv
  change (N-M).IsRoot (x:ℂ)
  rw [IsRoot.def,he x hx,← TraceOsc.actual w 0 x hx]
  have hslack : TraceBridge.slack A w 0 = fun t => t - field A w t := by
    ext t
    simp [TraceBridge.slack,dual,field]
  rw [hslack,hg,hu]
  simp

lemma derivative_zero {μ : Measure ℝ} [NullSingletonClass μ]
    {f : ℝ → ℝ} {c : ℝ} (he : ∀ᵐ y ∂μ, f y = c) (hx : x ∈ μ.support)
    (hd : DifferentiableAt ℝ f x) : deriv f x = 0 := by
  by_contra hn
  obtain ⟨U,hU,hs⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp
    (hd.hasDerivAt.eventually_ne (c:=c) hn)
  have hu : ∀ᵐ y ∂μ, y ≠ x := by rw [ae_iff]; simp
  have hz : μ U = 0 := by
    apply measure_mono_null _ (ae_iff.mp (he.and hu))
    intro y hy h
    exact hs ⟨hy,h.2⟩ h.1
  exact ((Measure.mem_support_iff_forall x).mp hx U hU).ne' hz

variable {K : Set ℝ} {H : ℝ}

/-- Strict inequality for real products, with no restrictions on
multiplicity, primitivity or shared roots among the factors. -/
theorem strict (hk : IsCompact K) (h : Lower K H)
    (hd : ∀ p ∈ A, 0 < p.natDegree) (hw : ∀ p ∈ A, 0 ≤ w p) (hm : 0 < mass A w) :
    ∃ x ∈ K, regular A x ∧ -H*mass A w < field A w x := by
  obtain ⟨ν,hν⟩ := ChebDual.certificate hk h
  let μ := (ν : Measure K).map Subtype.val
  have ht : ChebEnergy.Tests μ H := ChebCertificate.push hν
  have := ht.1
  have := ChebStrict.diffuse ht
  have hs : ∀ᵐ x ∂μ, x ∈ K :=
    (ae_map_iff measurable_subtype_coe.aemeasurable hk.measurableSet).mpr
      (Eventually.of_forall fun x : K => x.property)
  have hn (p : P) (hp : p ∈ A) : p ≠ 0 := by
    intro he
    have hh := hd p hp
    simp [he] at hh
  have hr : ∀ᵐ x : ℝ ∂μ, regular A x :=
    (eventually_all_finset A).mpr (fun p hp => ht.2.2 p (hn p hp))
  let g (p : P) (x : ℝ) := w p * log ‖aeval (x:ℂ) p‖
  have hi (p : P) (hp : p ∈ A) : Integrable (g p) μ :=
    (ht.2.1 p (hn p hp)).1.const_mul _
  have hu : Integrable (field A w) μ := integrable_finsetSum A hi
  have hl : -H * mass A w ≤ ∫ x, field A w x ∂μ := by
    change _ ≤ ∫ x, ∑ p ∈ A, g p x ∂μ
    rw [integral_finsetSum A hi,mass,Finset.mul_sum]
    refine Finset.sum_le_sum fun p hp => ?_
    unfold g
    rw [integral_const_mul,mul_left_comm]
    exact mul_le_mul_of_nonneg_left (ht.2.1 p (hn p hp)).2 (hw p hp)
  by_contra! hbad
  let t := -H * mass A w
  have hn' : 0 ≤ᵐ[μ] (fun x => t - field A w x) :=
    (hs.and hr).mono (fun x hx => sub_nonneg.mpr (hbad x hx.1 hx.2))
  have hz : (∫ x, t - field A w x ∂μ) = 0 := by
    apply le_antisymm _ (integral_nonneg_of_ae hn')
    rw [integral_sub (integrable_const _) hu,integral_const,probReal_univ,one_smul]
    exact sub_nonpos.mpr hl
  have he : ∀ᵐ x ∂μ, field A w x = t := by
    filter_upwards [(integral_eq_zero_iff_of_nonneg_ae hn' ((integrable_const _).sub hu)).mp hz]
      with x hx
    exact (sub_eq_zero.mp hx).symm
  have hc : ∀ᵐ x ∂μ, x ∉ {y : ℝ | regular A y ∧ deriv (field A w) y = 0} := by
    rw [ae_iff]
    simpa only [not_not,Set.mem_ofPred_eq] using (finite_critical hd hw hm).measure_zero μ
  obtain ⟨x,hx,hx',ht'⟩ := (hr.and ((show ∀ᵐ x ∂μ, x ∈ μ.support from
    Measure.support_mem_ae).and hc)).exists
  exact ht' ⟨hx,derivative_zero he hx' (diff w hx)⟩

/-- A compact parameter space for normalized weights. -/
abbrev Box := P → Set.Icc (0:ℝ) 1

def weights (v : Box) (p : P) := (v p).val

def failures (A : Finset P) (K : Set ℝ) : Set ℝ :=
  {T | ∃ v : Box, mass A (weights v) = 1 ∧
    ∀ x ∈ K, regular A x → field A (weights v) x ≤ -T}

lemma failures_closed (A : Finset P) (K : Set ℝ) : IsClosed (failures A K) := by
  let S := {v : ℝ × Box | mass A (weights v.2) = 1} ∩
    ⋂ (x : ℝ) (_ : x ∈ K) (_ : regular A x),
      {v : ℝ × Box | field A (weights v.2) x ≤ -v.1}
  have hs : IsClosed S := by
    have hc (p : P) : Continuous (fun v : ℝ × Box => weights v.2 p) :=
      continuous_subtype_val.comp ((continuous_apply p).comp continuous_snd)
    refine IsClosed.inter (isClosed_eq ?_ continuous_const)
      (isClosed_iInter fun x => isClosed_iInter fun _ =>
        isClosed_iInter fun _ => isClosed_le ?_ continuous_fst.neg)
    · exact continuous_finsetSum A (fun p _ => (hc p).mul continuous_const)
    exact continuous_finsetSum A (fun p _ => (hc p).mul continuous_const)
  have he : failures A K = Prod.fst '' S := by
    ext T
    constructor
    · rintro ⟨v,hv,h⟩
      exact ⟨(T,v),⟨hv,Set.mem_iInter.mpr (fun x => Set.mem_iInter.mpr (fun hx =>
        Set.mem_iInter.mpr (fun hr => h x hx hr)))⟩,rfl⟩
    rintro ⟨⟨T,v⟩,⟨hv,h⟩,rfl⟩
    exact ⟨v,hv,fun x hx hr => Set.mem_iInter.mp
      (Set.mem_iInter.mp (Set.mem_iInter.mp h x) hx) hr⟩
  rw [he]
  exact isClosedMap_fst_of_compactSpace S hs

lemma near (hk : IsCompact K) (h : Lower K H)
    (hd : ∀ p ∈ A, 0 < p.natDegree) :
    ∀ᶠ T in 𝓝 H, ∀ v : Box, mass A (weights v) = 1 →
      ∃ x ∈ K, regular A x ∧ -T < field A (weights v) x := by
  have hn : H ∉ failures A K := by
    rintro ⟨v,hv,hbad⟩
    obtain ⟨x,hx,hr,hu⟩ := strict hk h hd (w:=weights v)
      (fun p _ => (v p).property.1) (zero_lt_one.trans_eq hv.symm)
    rw [hv,mul_one] at hu
    exact hu.not_ge (hbad x hx hr)
  filter_upwards [(failures_closed A K).isOpen_compl.mem_nhds hn] with T hT
  intro v hv
  by_contra! hbad
  exact hT ⟨v,hv,hbad⟩

/-- Uniform positive separation, homogeneous in the total degree. -/
theorem uniform (hk : IsCompact K) (h : Lower K H)
    (hd : ∀ p ∈ A, 0 < p.natDegree) :
    ∃ T < H, ∀ u : P → ℝ, (∀ p ∈ A, 0 ≤ u p) → 0 < mass A u →
      ∃ x ∈ K, regular A x ∧ -T * mass A u < field A u x := by
  obtain ⟨T,hT,ht⟩ := (((near hk h hd).filter_mono
    (show 𝓝[<] H ≤ 𝓝 _ from nhdsWithin_le_nhds)).and eventually_mem_nhdsWithin).exists
  refine ⟨T,ht,?_⟩
  intro u hu hm
  let v : Box := fun p => Set.projIcc 0 1 zero_le_one (u p/mass A u)
  have hv (p : P) (hp : p ∈ A) : weights v p = u p/mass A u := by
    have hd' : (1:ℝ) ≤ p.natDegree := by exact_mod_cast hd p hp
    have hu' : u p ≤ mass A u := (le_mul_of_one_le_right (hu p hp) hd').trans
      (Finset.single_le_sum (f:=fun q => u q * (q.natDegree:ℝ))
        (fun q hq => mul_nonneg (hu q hq) (Nat.cast_nonneg _)) hp)
    have he : u p/mass A u ∈ Set.Icc (0:ℝ) 1 :=
      ⟨div_nonneg (hu p hp) hm.le,(div_le_one hm).mpr hu'⟩
    rw [weights,show v p = _ from Set.projIcc_of_mem zero_le_one he]
  have he : mass A (weights v) = 1 := by
    have hs : mass A (weights v) = mass A u / mass A u := by
      rw [mass,mass,Finset.sum_div]
      apply Finset.sum_congr rfl
      intro p hp
      rw [hv p hp,div_mul_eq_mul_div]
      rfl
    exact hs.trans (div_self hm.ne')
  obtain ⟨x,hx,hr,hg⟩ := hT v he
  have hf : field A (weights v) x = field A u x / mass A u := by
    rw [field,field,Finset.sum_div]
    exact Finset.sum_congr rfl (fun p hp => by rw [hv p hp,div_mul_eq_mul_div])
  rw [hf,lt_div_iff₀ hm] at hg
  exact ⟨x,hx,hr,hg⟩

/-- Arbitrary powers, and an arbitrary integral prefactor.
Allowing leading content here covers the nonprimitive case. -/
def supported (A : Finset P) (q : P) : Prop :=
  ∃ (c : ℤ) (n : P → ℕ), q = C c * ∏ p ∈ A, p ^ n p

theorem powers (hk : IsCompact K) (h : Lower K H)
    (hd : ∀ p ∈ A, 0 < p.natDegree) :
    ∃ T < H, ∀ q : P, supported A q → 0 < q.natDegree →
      ∃ x ∈ K, exp (-T*q.natDegree) < ‖aeval (x:ℂ) q‖ := by
  obtain ⟨T,hT,ht⟩ := uniform hk h hd
  refine ⟨T,hT,?_⟩
  rintro _ ⟨c,n,rfl⟩ hq
  have hc : c ≠ 0 := by
    intro he
    simp [he] at hq
  have hn (p : P) (hp : p ∈ A) : p ^ n p ≠ 0 := by
    apply pow_ne_zero
    intro he
    have hh := hd p hp
    simp [he] at hh
  let w := fun p : P => (n p:ℝ)
  have he : (((C c * ∏ p ∈ A, p ^ n p).natDegree):ℝ) = mass A w := by
    rw [natDegree_C_mul hc,natDegree_prod _ _ hn]
    simp only [natDegree_pow,Nat.cast_sum,Nat.cast_mul,mass,w]
  obtain ⟨x,hx,hr,hu⟩ := ht w (fun _ _ => Nat.cast_nonneg _)
    (by rw [← he]; exact_mod_cast hq)
  refine ⟨x,hx,?_⟩
  rw [he,map_mul,map_prod,aeval_C]
  have hc' : 1 ≤ ‖algebraMap ℤ ℂ c‖ := by
    change 1 ≤ ‖(c:ℂ)‖
    rw [Complex.norm_intCast]
    exact_mod_cast Int.one_le_abs hc
  rw [norm_mul,norm_prod]
  refine lt_of_lt_of_le ?_ (le_mul_of_one_le_left
    (Finset.prod_nonneg (fun _ _ => norm_nonneg _)) hc')
  have hp (p : P) (hi : p ∈ A) : 0 < ‖aeval (x:ℂ) (p ^ n p)‖ :=
    norm_pos_iff.mpr (by rw [map_pow]; exact pow_ne_zero _ (hr p hi))
  have hl := log_prod (s:=A) (f:=fun p => ‖aeval (x:ℂ) (p ^ n p)‖)
    (fun p hi => (hp p hi).ne')
  apply (lt_log_iff_exp_lt (Finset.prod_pos hp)).mp
  rw [hl]
  simpa only [field,w,map_pow,norm_pow,log_pow] using hu

theorem escape {ι : Type*} {l : Filter ι} {q : ι → P} {T : ι → ℝ}
    (hk : IsCompact K) (h : Lower K H)
    (ht : Tendsto T l (𝓝 H)) (hd : ∀ᶠ n in l, 0 < (q n).natDegree)
    (hu : ∀ᶠ n in l, ∀ x ∈ K, ‖aeval (x:ℂ) (q n)‖ ≤ exp (-(T n)*(q n).natDegree))
    (hA : ∀ p ∈ A, 0 < p.natDegree) :
    ∀ᶠ n in l, ¬ supported A (q n) := by
  obtain ⟨t,ht',he⟩ := powers hk h hA
  filter_upwards [ht.eventually_const_lt ht',hd,hu] with n hn hp hx
  intro hs
  obtain ⟨x,hx',hf⟩ := he _ hs hp
  exact hf.not_ge ((hx x hx').trans (exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (neg_le_neg hn.le) (Nat.cast_nonneg _))))

#print axioms finite_critical
#print axioms strict
#print axioms uniform
#print axioms powers
#print axioms escape
end ChebFactors
end


