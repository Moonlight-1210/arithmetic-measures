import ChebProduct
import TraceArcsineFour
/-!
The threshold for the integer Chebyshev lower inequalities on an interval.
A rescaled arcsine test shows feasibility and bounds the leading
coefficient at every degree. Compactness closes the feasible ray.
-/
noncomputable section
open Real Filter Metric MeasureTheory Polynomial TraceRoots TraceArcsine TraceArcsineFour ChebProduct
open scoped Classical
namespace ChebValue

def value (K : Set ℝ) := sInf {H : ℝ | Lower K H}

lemma law_bounds : ∀ᵐ x ∂law, x ∈ Set.Icc (0:ℝ) 4 := by
  apply (ae_map_iff cont.measurable.aemeasurable measurableSet_Icc).mpr
  filter_upwards [on_sphere] with u hu
  have hn : ‖u‖ = 1 := by simpa [mem_sphere_iff_norm] using hu
  have h := abs_le.mp ((Complex.abs_re_le_norm u).trans hn.le)
  constructor <;> unfold point <;> linarith

/-- A point in the standard interval attaining a nonnegative sum,
with the entire finite singular set excluded. -/
lemma root_witness (s : Multiset ℂ) :
    ∃ x ∈ Set.Icc (0:ℝ) 4, (x:ℂ) ∉ s ∧ 0 ≤ rootSum s x := by
  have hs : ∀ᵐ x : ℝ ∂law, (x:ℂ) ∉ s := by
    rw [ae_iff]
    simpa only [not_not,Set.preimage,Finset.mem_coe,Multiset.mem_toFinset] using
      ((s.toFinset.finite_toSet.preimage Complex.ofReal_injective.injOn).measure_zero law)
  obtain ⟨hi,hl⟩ := root_test s
  by_contra! h
  have hn : ∀ᵐ x ∂law, rootSum s x < 0 :=
    (law_bounds.and hs).mono fun x hx => h x hx.1 hx.2
  have hn' : 0 ≤ᵐ[law] (fun x => -rootSum s x) :=
    hn.mono fun _ hx => neg_nonneg.mpr hx.le
  have hz : (∫ x, -rootSum s x ∂law) = 0 := by
    apply le_antisymm _ (integral_nonneg_of_ae hn')
    rw [integral_neg]
    exact neg_nonpos.mpr hl
  obtain ⟨x,hx,he⟩ := (hn.and ((integral_eq_zero_iff_of_nonneg_ae hn' hi.neg).mp hz)).exists
  change -rootSum s x = 0 at he
  linarith

variable {a b H : ℝ} {K : Set ℝ}

lemma affine_log (a r x : ℝ) (hr : 0 < r) (z : ℂ)
    (hx : (x:ℂ) ≠ (z-a)/r) :
    log ‖((a+r*x:ℝ):ℂ)-z‖ = log r + log ‖(x:ℂ)-(z-a)/r‖ := by
  have hr' : (r:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have he : ((a+r*x:ℝ):ℂ)-z = r*((x:ℂ)-(z-a)/r) := by
    push_cast
    field_simp
    ring
  rw [he,norm_mul,log_mul (norm_ne_zero_iff.mpr hr')
    (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hx)),Complex.norm_real,norm_of_nonneg hr.le]

theorem affine_lower (a r : ℝ) (hr : 0 < r) (p : P) (hp : p ≠ 0) :
    ∃ y ∈ Set.Icc a (a+4*r), aeval (y:ℂ) p ≠ 0 ∧
      logLead p + p.natDegree * log r ≤ log ‖aeval (y:ℂ) p‖ := by
  let f := fun z : ℂ => (z-a)/r
  obtain ⟨x,hx,hs,hl⟩ := root_witness ((p.aroots ℂ).map f)
  have hx' (z : ℂ) (hz : z ∈ p.aroots ℂ) : (x:ℂ) ≠ f z :=
    fun e => hs (Multiset.mem_map.mpr ⟨z,hz,e.symm⟩)
  let y := a+r*x
  have hy : (y:ℂ) ∉ p.aroots ℂ := by
    intro hz
    apply hx' y hz
    unfold f y
    push_cast
    have hr' : (r:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
    field_simp
    ring
  have hy' : y ∈ Set.Icc a (a+4*r) :=
    ⟨le_add_of_nonneg_right (mul_nonneg hr.le hx.1),
     add_le_add_right (by linarith [mul_le_mul_of_nonneg_left hx.2 hr.le]) a⟩
  have hs' : ((p.aroots ℂ).map (fun z => log ‖(y:ℂ)-z‖)).sum =
      p.natDegree*log r + rootSum ((p.aroots ℂ).map f) x := by
    unfold rootSum
    rw [Multiset.map_map,← TraceExceptions.sum_const_root p,← Multiset.sum_map_add]
    congr 1
    exact Multiset.map_congr rfl (fun z hz => affine_log a r x hr z (hx' z hz))
  refine ⟨y,hy',?_⟩
  rw [fact_eval]
  obtain ⟨hn,he⟩ := lead_log_multiset p hp _ _ hy
  refine ⟨hn,?_⟩
  rw [he,hs']
  linarith

theorem feasible (h : a < b) :
    Lower (Set.Icc a b) (-log ((b-a)/4)) := by
  intro p hp
  obtain ⟨x,hx,hn,hl⟩ := affine_lower a ((b-a)/4) (by linarith) p hp
  rw [show a+4*((b-a)/4)=b by ring] at hx
  refine ⟨x,hx,(le_log_iff_exp_le (norm_pos_iff.mpr hn)).mp ?_⟩
  linarith [lead_nonneg hp]

lemma closed (hk : IsCompact K) (hne : K.Nonempty) :
    IsClosed {H : ℝ | Lower K H} := by
  have he : {H : ℝ | Lower K H} =
      ⋂ (p : P) (_ : p ≠ 0), {H : ℝ | ∃ x ∈ K, exp (-H*p.natDegree) ≤ ‖aeval (x:ℂ) p‖} := by
    ext H
    simp only [Set.mem_iInter,Set.mem_ofPred_eq,Lower]
  rw [he]
  refine isClosed_iInter fun p => isClosed_iInter fun _ => ?_
  have hc : Continuous (fun x : ℝ => ‖aeval (x:ℂ) p‖) :=
    (p.continuous_aeval.comp Complex.continuous_ofReal).norm
  obtain ⟨y,hy,hmax⟩ := hk.exists_isMaxOn hne hc.continuousOn
  have e : {H : ℝ | ∃ x ∈ K, exp (-H*p.natDegree) ≤ ‖aeval (x:ℂ) p‖} =
      {H : ℝ | exp (-H*p.natDegree) ≤ ‖aeval (y:ℂ) p‖} := by
    ext H
    constructor
    · rintro ⟨x,hx,h⟩
      exact h.trans (hmax hx)
    exact fun h => ⟨y,hy,h⟩
  rw [e]
  exact isClosed_le (by fun_prop) continuous_const

lemma bounded (hk : IsCompact K) (hne : K.Nonempty) : BddBelow {H : ℝ | Lower K H} := by
  obtain ⟨y,hy,hmax⟩ := hk.exists_isMaxOn hne
    (show Continuous (fun x : ℝ => ‖(x:ℂ)‖) from Complex.continuous_ofReal.norm).continuousOn
  refine ⟨-log ‖(y:ℂ)‖,fun H h => ?_⟩
  obtain ⟨x,hx,he⟩ := (show Lower K H from h) X X_ne_zero
  rw [natDegree_X,Nat.cast_one,mul_one,aeval_X] at he
  have hl := log_le_log (exp_pos _) (he.trans (hmax hx))
  rw [log_exp] at hl
  linarith

theorem minimum (hk : IsCompact K) (h : Lower K H) :
    IsLeast {T : ℝ | Lower K T} (value K) :=
  ⟨(closed hk h.nonempty).csInf_mem ⟨H,h⟩ (bounded hk h.nonempty),
    fun _ hT => csInf_le (bounded hk h.nonempty) hT⟩

theorem interval_min (h : a < b) :
    IsLeast {H : ℝ | Lower (Set.Icc a b) H} (value (Set.Icc a b)) :=
  minimum isCompact_Icc (feasible h)

lemma interval_upper (h : a < b) : value (Set.Icc a b) ≤ -log ((b-a)/4) :=
  (interval_min h).2 (feasible h)

def cubic : P := X * (1-X) * (C 2*X-1)

lemma cubic_degree : cubic.natDegree = 3 := by
  have h₁ : ((1:P)-X).natDegree = 1 := by
    rw [natDegree_sub_eq_right_of_natDegree_lt (by simp), natDegree_X]
  have h₂ : (C (2:ℤ)*X-1).natDegree = 1 := by
    rw [natDegree_sub_eq_left_of_natDegree_lt
      (by rw [natDegree_C_mul (by norm_num)]; simp),natDegree_C_mul (by norm_num),natDegree_X]
  have hn : (1:P)-X ≠ 0 := fun h => by simp [h] at h₁
  have hn' : C (2:ℤ)*X-1 ≠ 0 := fun h => by rw [h] at h₂; simp at h₂
  rw [cubic,natDegree_mul (mul_ne_zero X_ne_zero hn) hn',natDegree_mul X_ne_zero hn,
    h₁,h₂,natDegree_X]

lemma cubic_norm (x : ℝ) (hx : x ∈ Set.Icc (0:ℝ) 1) :
    ‖aeval (x:ℂ) cubic‖ ≤ 25/256 := by
  have he : aeval (x:ℂ) cubic = ((x*(1-x)*(2*x-1) : ℝ):ℂ) := by
    simp only [cubic,map_mul,map_sub,aeval_X,map_one,aeval_C]
    norm_num
  rw [he,Complex.norm_real,Real.norm_eq_abs,abs_mul,
    abs_of_nonneg (mul_nonneg hx.1 (sub_nonneg.mpr hx.2))]
  let t := |2*x-1|
  have ht : t^2 = (2*x-1)^2 := sq_abs _
  have hd : x * (1-x) = (1-t^2)/4 := by rw [ht]; ring
  have hu : 1-t^2 ≤ 5/4-t := by linarith [sq_nonneg (t-1/2)]
  change x * (1-x) * t ≤ 25/256
  rw [hd]
  linarith [mul_le_mul_of_nonneg_right hu (show 0 ≤ t from abs_nonneg _),sq_nonneg (t-5/8)]

lemma unit_bound : log (256/25) / 3 ≤ value (Set.Icc (0:ℝ) 1) := by
  have h : Lower (Set.Icc (0:ℝ) 1) (value (Set.Icc (0:ℝ) 1)) :=
    (interval_min zero_lt_one).1
  have hn : cubic ≠ 0 := by
    intro he
    have hd := cubic_degree
    simp [he] at hd
  obtain ⟨x,hx,he⟩ := h cubic hn
  have hl := log_le_log (exp_pos _) (he.trans (cubic_norm x hx))
  rw [log_exp,cubic_degree,show (25:ℝ)/256=(256/25:ℝ)⁻¹ by norm_num,log_inv] at hl
  push_cast at hl
  linarith

theorem unit_strict : log 2 < value (Set.Icc (0:ℝ) 1) := by
  have h := log_lt_log (show (0:ℝ) < 2^3 by norm_num)
    (show (2:ℝ)^3 < 256/25 by norm_num)
  rw [log_pow] at h
  push_cast at h
  linarith [unit_bound]

#print axioms unit_strict
#print axioms affine_lower
#print axioms interval_min
end ChebValue
end
