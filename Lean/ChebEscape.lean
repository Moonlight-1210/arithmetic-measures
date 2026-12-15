import ChebFactors
/-!
A uniform positive share of degree outside any prescribed finite list.

Work on a nondegenerate real interval. For each fixed finite list of
nonconstant integer polynomials there is a neighbourhood of the optimal
level and a strictly positive proportion such that every product satisfying
the prescribed norm bound must use at least that proportion of its degree
in the remaining factor. The remaining factor is an arbitrary nonzero
integer polynomial and can contain further copies of the listed factors.
The constants may depend on the interval and on the list.
-/
noncomputable section
open Real MeasureTheory Polynomial Filter TraceRoots ChebProduct ChebValue ChebFactors TraceMajorant
open scoped Classical Topology
namespace ChebEscape

variable {a b H : ℝ} {A : Finset P}

/-- One compact subinterval of positive length, avoiding the roots. -/
structure Window (a b : ℝ) (A : Finset P) where
  c : ℝ
  r : ℝ
  pos : 0 < r
  inside : Set.Icc c (c+4*r) ⊆ Set.Icc a b
  reg : ∀ x ∈ Set.Icc c (c+4*r), regular A x

lemma window (hab : a < b) {w : P → ℝ} {x : ℝ}
    (hx : x ∈ Set.Icc a b) (hr : regular A x) (hu : -H < field A w x) :
    ∃ I : Window a b A, ∀ y ∈ Set.Icc I.c (I.c+4*I.r), -H < field A w y := by
  have he : ∀ᶠ y : ℝ in 𝓝 x, regular A y := by
    refine (eventually_all_finset A).mpr fun p hp => ?_
    exact (p.continuous_aeval.comp Complex.continuous_ofReal).continuousAt.eventually_ne (hr p hp)
  have hl : ∀ᶠ y in 𝓝 x, -H < field A w y :=
    ((diff w hr).continuousAt).eventually (lt_mem_nhds hu)
  obtain ⟨ε,hε,hs⟩ := Metric.mem_nhds_iff.mp (he.and hl)
  let c := max a (x-ε/2)
  let d := min b (x+ε/2)
  have hcd : c < d := by
    unfold c d
    exact max_lt (lt_min hab (by linarith [hx.1]))
      (lt_min (by linarith [hx.2]) (by linarith))
  let r := (d-c)/4
  have hr' : 0 < r := by unfold r; linarith
  have hd : c+4*r = d := by unfold r; ring
  have hk : Set.Icc c (c+4*r) ⊆ Set.Icc a b := by
    rw [hd]
    exact Set.Icc_subset_Icc (le_max_left _ _) (min_le_left _ _)
  have ht (y : ℝ) (hy : y ∈ Set.Icc c (c+4*r)) : regular A y ∧ -H < field A w y := by
    apply hs
    rw [Metric.mem_ball,Real.dist_eq,abs_lt]
    rw [hd] at hy
    have h₁ := (le_max_right a (x-ε/2)).trans hy.1
    have h₂ := hy.2.trans (min_le_right b (x+ε/2))
    constructor <;> linarith
  exact ⟨⟨c,r,hr',hk,fun y hy => (ht y hy).1⟩,fun y hy => (ht y hy).2⟩

abbrev Param := (ℝ × ℝ) × Box

def badOn (I : Window a b A) : Set Param :=
  {v | ∃ x ∈ Set.Icc I.c (I.c+4*I.r),
    field A (weights v.2) x + v.1.2 * log I.r ≤ -v.1.1}

lemma closed_on (I : Window a b A) : IsClosed (badOn I) := by
  let J := Set.Icc I.c (I.c+4*I.r)
  have hc : Continuous (fun v : Param × J =>
      field A (weights v.1.2) v.2 + v.1.1.2 * log I.r) := by
    refine Continuous.add (continuous_finsetSum A fun p hp => ?_) (by fun_prop)
    have hf : Continuous (fun v : Param × J => weights v.1.2 p) :=
      continuous_subtype_val.comp ((continuous_apply p).comp
        (continuous_snd.comp continuous_fst))
    have he : Continuous (fun v : Param × J => aeval (v.2:ℂ) p) :=
      ((p.continuous_aeval.comp Complex.continuous_ofReal).comp continuous_subtype_val).comp
        continuous_snd
    exact hf.mul (he.norm.log fun v => norm_ne_zero_iff.mpr (I.reg v.2 v.2.property p hp))
  let S := {v : Param × J |
    field A (weights v.1.2) v.2 + v.1.1.2 * log I.r ≤ -v.1.1.1}
  have he : badOn I = Prod.fst '' S := by
    ext v
    constructor
    · rintro ⟨x,hx,h⟩
      exact ⟨(v,⟨x,hx⟩),h,rfl⟩
    rintro ⟨⟨v,x⟩,h,rfl⟩
    exact ⟨x.val,x.property,h⟩
  rw [he]
  have : CompactSpace J := isCompact_iff_compactSpace.mp isCompact_Icc
  exact isClosedMap_fst_of_compactSpace S (isClosed_le hc (by fun_prop))

def bad (a b : ℝ) (A : Finset P) : Set (ℝ × ℝ) :=
  Prod.fst '' ({v : Param | mass A (weights v.2) + v.1.2 = 1} ∩
    ⋂ I : Window a b A, badOn I)

lemma closed (a b : ℝ) (A : Finset P) : IsClosed (bad a b A) := by
  apply isClosedMap_fst_of_compactSpace
  refine IsClosed.inter (isClosed_eq ?_ continuous_const) (isClosed_iInter closed_on)
  refine Continuous.add (continuous_finsetSum A fun p _ => ?_) (by fun_prop)
  exact (continuous_subtype_val.comp ((continuous_apply p).comp continuous_snd)).mul
    continuous_const

lemma not_bad (hab : a < b) (h : Lower (Set.Icc a b) H)
    (hd : ∀ p ∈ A, 0 < p.natDegree) : (H,0) ∉ bad a b A := by
  rintro ⟨⟨⟨T,d⟩,v⟩,⟨hv,hs⟩,he⟩
  change (T,d) = (H,0) at he
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
  change mass A (weights v) + 0 = 1 at hv
  rw [add_zero] at hv
  obtain ⟨x,hx,hr,hu⟩ := ChebFactors.strict (A:=A) (w:=weights v)
    isCompact_Icc h hd (fun p _ => (v p).property.1) (zero_lt_one.trans_eq hv.symm)
  rw [hv,mul_one] at hu
  obtain ⟨I,hi⟩ := window hab hx hr hu
  obtain ⟨y,hy,hf⟩ := Set.mem_iInter.mp hs I
  exact (hi y hy).not_ge (by simpa using hf)

lemma separation (hab : a < b) (h : Lower (Set.Icc a b) H)
    (hd : ∀ p ∈ A, 0 < p.natDegree) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ T d : ℝ, |T-H| < ε → 0 ≤ d → (T,d) ∈ bad a b A → ε ≤ d := by
  obtain ⟨ε,hε,hs⟩ := Metric.mem_nhds_iff.mp
    ((closed a b A).isOpen_compl.mem_nhds (not_bad hab h hd))
  refine ⟨ε,hε,fun T d ht hd' hf => le_of_not_gt fun he => ?_⟩
  apply hs _ hf
  rw [Metric.mem_ball,Prod.dist_eq,Real.dist_eq,Real.dist_eq]
  exact max_lt ht (by simpa [abs_of_nonneg hd'] using he)

lemma normalize (n : P → ℕ) {D : ℝ} (hD : 0 < D)
    (hd : ∀ p ∈ A, 0 < p.natDegree)
    (hm : mass A (fun p => n p) ≤ D) :
    ∃ v : Box, mass A (weights v) = mass A (fun p => n p) / D ∧
      ∀ x, field A (weights v) x = field A (fun p => n p) x / D := by
  let v : Box := fun p => Set.projIcc 0 1 zero_le_one ((n p:ℝ)/D)
  have hv (p : P) (hp : p ∈ A) : weights v p = (n p:ℝ)/D := by
    have hd' : (1:ℝ) ≤ p.natDegree := by exact_mod_cast hd p hp
    have hu' : (n p:ℝ) ≤ mass A (fun q => n q) :=
      (le_mul_of_one_le_right (Nat.cast_nonneg _) hd').trans
        (Finset.single_le_sum (f:=fun q => (n q:ℝ) * (q.natDegree:ℝ))
          (fun q _ => mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hp)
    have he : (n p:ℝ)/D ∈ Set.Icc (0:ℝ) 1 :=
      ⟨div_nonneg (Nat.cast_nonneg _) hD.le,(div_le_one hD).mpr (hu'.trans hm)⟩
    rw [weights,show v p = _ from Set.projIcc_of_mem zero_le_one he]
  refine ⟨v,?_,fun x => ?_⟩
  · rw [mass,mass,Finset.sum_div]
    exact Finset.sum_congr rfl (fun p hp => by rw [hv p hp,div_mul_eq_mul_div])
  rw [field,field,Finset.sum_div]
  exact Finset.sum_congr rfl (fun p hp => by rw [hv p hp,div_mul_eq_mul_div])

variable {q R : P} {n : P → ℕ} {T : ℝ}

lemma log_product (he : q = R * ∏ p ∈ A, p ^ n p) {x : ℝ}
    (hr : regular A x) (hR : aeval (x:ℂ) R ≠ 0)
    (hu : ‖aeval (x:ℂ) q‖ ≤ exp (-T*q.natDegree)) :
    log ‖aeval (x:ℂ) R‖ + field A (fun p => n p) x ≤ -T*q.natDegree := by
  have hp (p : P) (hi : p ∈ A) : 0 < ‖aeval (x:ℂ) (p ^ n p)‖ :=
    norm_pos_iff.mpr (by rw [map_pow]; exact pow_ne_zero _ (hr p hi))
  have ht := Finset.prod_pos hp
  have he' : ‖aeval (x:ℂ) q‖ = ‖aeval (x:ℂ) R‖ * ∏ p ∈ A, ‖aeval (x:ℂ) (p ^ n p)‖ := by
    rw [he,map_mul,map_prod,norm_mul,norm_prod]
  rw [he'] at hu
  have hl := log_le_log (mul_pos (norm_pos_iff.mpr hR) ht) hu
  rw [log_exp,log_mul (norm_ne_zero_iff.mpr hR) ht.ne',
    log_prod (fun p hi => (hp p hi).ne')] at hl
  simpa only [field,map_pow,norm_pow,log_pow] using hl

lemma bad_of_bound (hd : ∀ p ∈ A, 0 < p.natDegree)
    (he : q = R * ∏ p ∈ A, p ^ n p) (hq : 0 < q.natDegree)
    (hu : ∀ x ∈ Set.Icc a b, ‖aeval (x:ℂ) q‖ ≤ exp (-T*q.natDegree)) :
    (T,(R.natDegree:ℝ)/q.natDegree) ∈ bad a b A := by
  have hR : R ≠ 0 := by
    intro hz
    simp [he,hz] at hq
  have hn (p : P) (hp : p ∈ A) : p ^ n p ≠ 0 := by
    apply pow_ne_zero
    intro hz
    have hh := hd p hp
    simp [hz] at hh
  let D : ℝ := q.natDegree
  have hD : 0 < D := by unfold D; exact_mod_cast hq
  have hm : D = R.natDegree + mass A (fun p => n p) := by
    unfold D
    rw [he,natDegree_mul hR (Finset.prod_ne_zero_iff.mpr hn),natDegree_prod _ _ hn]
    simp only [natDegree_pow,Nat.cast_sum,Nat.cast_mul,Nat.cast_add,mass]
  obtain ⟨v,hv,hf⟩ := normalize n hD hd (by linarith [Nat.cast_nonneg (α:=ℝ) R.natDegree])
  refine ⟨((T,(R.natDegree:ℝ)/D),v),⟨?_,Set.mem_iInter.mpr ?_⟩,rfl⟩
  · change mass A (weights v) + R.natDegree/D = 1
    rw [hv,← add_div,add_comm,← hm,div_self hD.ne']
  intro I
  obtain ⟨x,hx,hr,hl⟩ := affine_lower I.c I.r I.pos R hR
  refine ⟨x,hx,?_⟩
  change field A (weights v) x + R.natDegree/D * log I.r ≤ -T
  rw [hf,div_mul_eq_mul_div,← add_div,div_le_iff₀ hD]
  have hh := log_product he (I.reg x hx) hr (hu x (I.inside hx))
  unfold D
  linarith [TraceArcsine.lead_nonneg hR]

/-- Uniform version, with a factor list fixed in advance and unrestricted
powers. The positive surplus in degree persists below the threshold. -/
theorem proportion (hab : a < b) (h : Lower (Set.Icc a b) H)
    (hd : ∀ p ∈ A, 0 < p.natDegree) :
    ∃ T < H, ∃ ε : ℝ, 0 < ε ∧ ∀ (q R : P) (n : P → ℕ),
      q = R * ∏ p ∈ A, p ^ n p → 0 < q.natDegree →
      (∀ x ∈ Set.Icc a b, ‖aeval (x:ℂ) q‖ ≤ exp (-T*q.natDegree)) →
      ε * (q.natDegree:ℝ) ≤ R.natDegree := by
  obtain ⟨ε,hε,hsep⟩ := separation hab h hd
  refine ⟨H-ε/2,by linarith,ε,hε,fun q R n he hq hu => ?_⟩
  have ht : |H-ε/2-H| < ε := abs_lt.mpr ⟨by linarith,by linarith⟩
  apply (le_div_iff₀ (show (0:ℝ) < q.natDegree by exact_mod_cast hq)).mp
  exact hsep _ _ ht (by positivity) (bad_of_bound hd he hq hu)

/-- Outside any fixed finite factor list, near-optimal sequences carry a
positive proportion of their degree, uniformly over all factorizations.
The bound is for each fixed list and does not claim a common constant. -/
theorem escape {ι : Type*} {l : Filter ι} {p : ι → P} {t : ι → ℝ}
    (hab : a < b) (hd : ∀ q ∈ A, 0 < q.natDegree)
    (ht : Tendsto t l (𝓝 (value (Set.Icc a b))))
    (hp : ∀ᶠ i in l, 0 < (p i).natDegree)
    (hu : ∀ᶠ i in l, ∀ x ∈ Set.Icc a b,
      ‖aeval (x:ℂ) (p i)‖ ≤ exp (-(t i)*(p i).natDegree)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ i in l, ∀ (R : P) (n : P → ℕ),
      p i = R * ∏ q ∈ A, q ^ n q → ε * ((p i).natDegree:ℝ) ≤ R.natDegree := by
  obtain ⟨S,hS,ε,hε,hs⟩ := proportion hab (interval_min hab).1 hd
  refine ⟨ε,hε,?_⟩
  filter_upwards [ht.eventually_const_lt hS,hp,hu] with i hi hp' hu'
  intro R n he
  apply hs (p i) R n he hp'
  intro x hx
  exact (hu' x hx).trans (exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (neg_le_neg hi.le) (Nat.cast_nonneg _)))

#print axioms proportion
#print axioms escape
end ChebEscape
end

