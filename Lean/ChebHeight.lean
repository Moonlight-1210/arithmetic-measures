import ChebValue

/-!
Bounds for heights, with the actual multiplicities of all complex roots.
On an interval [a,a+4r] the bound is expressed in the coordinate (z-a)/r.
The contribution of a root vanishes when its distance from a is at most 8r.
The inequalities also hold for finite products with nonnegative real weights.
-/
noncomputable section
open Real Filter MeasureTheory Polynomial TraceRoots TraceArcsine TraceArcsineFour ChebValue
open scoped Classical
namespace ChebHeight

def cost (z : ℂ) : ℝ := log⁺ (‖z‖/8)

def scale (a r : ℝ) (z : ℂ) : ℂ := (z-a)/r

def zeros (a r : ℝ) (p : P) := (p.aroots ℂ).map (scale a r)

def height (a r : ℝ) (p : P) : ℝ := logLead p + ((zeros a r p).map cost).sum

def test (a r : ℝ) (p : P) (x : ℝ) : ℝ :=
  (logLead p + p.natDegree*log r) + rootSum (zeros a r p) x

variable {a r B : ℝ} {p : P}

lemma lower (z : ℂ) : cost z ≤ ∫ x : ℝ, log ‖(x:ℂ)-z‖ ∂law := by
  rw [cost,posLog_eq_log_max_one (by positivity)]
  rcases le_total (‖z‖/8) 1 with h | h
  · rw [max_eq_left h,log_one]
    exact (linear_test z).2
  rw [max_eq_right h]
  have hl : ∀ᵐ x : ℝ ∂law, log (‖z‖/8) ≤ log ‖(x:ℂ)-z‖ := by
    filter_upwards [law_bounds] with x hx
    apply log_le_log (lt_of_lt_of_le zero_lt_one h)
    have hu := norm_le_norm_sub_add z (x:ℂ)
    rw [norm_sub_rev z,Complex.norm_real,norm_of_nonneg hx.1] at hu
    linarith [hx.2]
  have hi := integral_mono_ae (integrable_const _) (linear_test z).1 hl
  simpa using hi

lemma sum_lower (s : Multiset ℂ) :
    (s.map cost).sum ≤ ∫ x, rootSum s x ∂law := by
  induction s using Multiset.induction_on with
  | empty => simp [rootSum]
  | cons z s ih =>
    have he : rootSum (z ::ₘ s) = fun x : ℝ => log ‖(x:ℂ)-z‖ + rootSum s x := by
      ext x
      simp [rootSum]
    rw [he,integral_add (linear_test z).1 (root_test s).1,Multiset.map_cons,Multiset.sum_cons]
    exact add_le_add (lower z) ih

lemma height_nonneg (a r : ℝ) (hp : p ≠ 0) : 0 ≤ height a r p := by
  refine add_nonneg (lead_nonneg hp) (Multiset.sum_nonneg ?_)
  intro t ht
  obtain ⟨z,_,rfl⟩ := Multiset.mem_map.mp ht
  exact posLog_nonneg

lemma test_int (a r : ℝ) (p : P) : Integrable (test a r p) law :=
  (integrable_const _).add (root_test _).1

lemma test_lower (a r : ℝ) (p : P) :
    height a r p + p.natDegree*log r ≤ ∫ x, test a r p x ∂law := by
  unfold test height
  rw [integral_add (integrable_const _) (root_test _).1,integral_const,probReal_univ,one_smul]
  linarith [sum_lower (zeros a r p)]

lemma ae_test (a : ℝ) (hr : 0 < r) (hp : p ≠ 0) :
    ∀ᵐ x : ℝ ∂law, aeval ((a+r*x:ℝ):ℂ) p ≠ 0 ∧
      log ‖aeval ((a+r*x:ℝ):ℂ) p‖ = test a r p x := by
  have hs : ∀ᵐ x : ℝ ∂law, (x:ℂ) ∉ zeros a r p := by
    rw [ae_iff]
    simpa only [not_not,Set.preimage,Finset.mem_coe,Multiset.mem_toFinset] using
      (((zeros a r p).toFinset.finite_toSet.preimage
        Complex.ofReal_injective.injOn).measure_zero law)
  filter_upwards [hs] with x hx
  have hx' (z : ℂ) (hz : z ∈ p.aroots ℂ) : (x:ℂ) ≠ scale a r z :=
    fun e => hx (Multiset.mem_map.mpr ⟨z,hz,e.symm⟩)
  let y := a+r*x
  have hy : (y:ℂ) ∉ p.aroots ℂ := by
    intro hz
    apply hx' y hz
    unfold scale y
    push_cast
    have hr' : (r:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
    field_simp
    ring
  have hs' : ((p.aroots ℂ).map (fun z => log ‖(y:ℂ)-z‖)).sum =
      p.natDegree*log r + rootSum (zeros a r p) x := by
    unfold rootSum zeros
    rw [Multiset.map_map,← TraceExceptions.sum_const_root p,← Multiset.sum_map_add]
    congr 1
    exact Multiset.map_congr rfl (fun z hz => affine_log a r x hr z (hx' z hz))
  rw [fact_eval]
  obtain ⟨hn,he⟩ := lead_log_multiset p hp _ _ hy
  refine ⟨hn,?_⟩
  rw [he,hs',← add_assoc]
  rfl

/-- Weighted height controlled by a pointwise dual inequality. -/
theorem weighted {ι : Type*} (hr : 0 < r) (s : Finset ι)
    (Q : ι → P) (w : ι → ℝ) (hp : ∀ i ∈ s, Q i ≠ 0) (hw : ∀ i ∈ s, 0 ≤ w i)
    (hu : ∀ y ∈ Set.Icc a (a+4*r), (∀ i ∈ s, aeval (y:ℂ) (Q i) ≠ 0) →
      ∑ i ∈ s, w i * log ‖aeval (y:ℂ) (Q i)‖ ≤ B) :
    (∑ i ∈ s, w i * height a r (Q i)) +
      (∑ i ∈ s, w i * (Q i).natDegree) * log r ≤ B := by
  have hs : ∀ᵐ x : ℝ ∂law, ∀ i ∈ s,
      aeval ((a+r*x:ℝ):ℂ) (Q i) ≠ 0 ∧
      log ‖aeval ((a+r*x:ℝ):ℂ) (Q i)‖ = test a r (Q i) x :=
    (eventually_all_finset s).mpr fun i hi => ae_test a hr (hp i hi)
  let F (i : ι) (x : ℝ) := w i * test a r (Q i) x
  have hi (i : ι) (_ : i ∈ s) : Integrable (F i) law := (test_int _ _ _).const_mul _
  have he : ∀ᵐ x : ℝ ∂law, ∑ i ∈ s, F i x ≤ B := by
    filter_upwards [law_bounds,hs] with x hx h
    have hm : a+r*x ∈ Set.Icc a (a+4*r) :=
      ⟨le_add_of_nonneg_right (mul_nonneg hr.le hx.1),
        add_le_add_right (by linarith [mul_le_mul_of_nonneg_left hx.2 hr.le]) a⟩
    have he' := hu _ hm (fun i hi' => (h i hi').1)
    rwa [Finset.sum_congr rfl (fun i hi' => congrArg (w i * ·) (h i hi').2)] at he'
  have ht := integral_mono_ae (integrable_finsetSum s hi) (integrable_const _) he
  rw [integral_finsetSum s hi,integral_const,probReal_univ,one_smul] at ht
  rw [Finset.sum_mul,← Finset.sum_add_distrib]
  refine le_trans (Finset.sum_le_sum ?_) ht
  intro i hi'
  unfold F
  rw [integral_const_mul,mul_assoc,← mul_add]
  exact mul_le_mul_of_nonneg_left (test_lower _ _ _) (hw i hi')

theorem single (hr : 0 < r) (hp : p ≠ 0)
    (hu : ∀ y ∈ Set.Icc a (a+4*r), ‖aeval (y:ℂ) p‖ ≤ exp B) :
    height a r p + p.natDegree*log r ≤ B := by
  have h := weighted (a:=a) (B:=B) hr ({p} : Finset P) id (fun _ => 1)
    (by simpa using hp) (by simp) (by
      intro y hy he
      have hl := log_le_log (norm_pos_iff.mpr (he p (Finset.mem_singleton_self _))) (hu y hy)
      simpa [log_exp] using hl)
  simpa using h

#print axioms weighted
#print axioms single
end ChebHeight
end
