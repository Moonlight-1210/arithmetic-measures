import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.PosLogEqCircleAverage
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
Local analytic estimates used in the trace argument. Real.log 0 is zero in Lean.
The circle-integral equalities are insensitive to the finitely many exceptional
points. The truncation lower bounds have strictly positive arguments.
-/
noncomputable section
open MeasureTheory Filter Metric Real
namespace TracePoisson

theorem log_max (a b : ℝ) (ha : 0 < a) (hb : 0 ≤ b) :
    log a + log⁺ (a⁻¹ * b) = log (max a b) := by
  rw [posLog_eq_log_max_one (by positivity), ← log_mul ha.ne' (by positivity)]
  rw [mul_max_of_nonneg _ _ ha.le, mul_one, ← mul_assoc, mul_inv_cancel₀ ha.ne', one_mul]

/-- The potential of the circle, including points on its circumference. -/
theorem circle_potential (z w : ℂ) (r : ℝ) (hr : 0 < r) :
    circleAverage (fun u => log ‖u - w‖) z r = log (max r ‖z-w‖) := by
  rw [circleAverage_log_norm_sub_const_eq_log_radius_add_posLog hr.ne']
  exact log_max _ _ hr (norm_nonneg _)

/-- Jensen formula for a linear factor, including a zero on the unit circle. -/
theorem affine_mean (a b : ℂ) :
    circleAverage (fun z => log ‖a*z+b‖) 0 1 = log (max ‖a‖ ‖b‖) := by
  by_cases ha : a = 0
  · simp [ha, circleAverage_const]
  have h : (fun z => log ‖a*z+b‖) =ᶠ[codiscreteWithin (sphere (0 : ℂ) |(1 : ℝ)|)]
      (fun z => log ‖a‖ + log ‖z - (-b/a)‖) := by
    filter_upwards [compl_singleton_mem_codiscreteWithin (-b/a)] with z hz
    have hz' : z ≠ -b/a := hz
    have heq : a*z+b = a*(z-(-b/a)) := by field_simp; ring
    rw [heq, norm_mul, log_mul (norm_ne_zero_iff.mpr ha)
      (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hz'))]
  rw [circleAverage_congr_codiscreteWithin h one_ne_zero,
    circleAverage_fun_add (circleIntegrable_const _ _ _) (circleIntegrable_log_norm_sub_const _),
    circleAverage_const, circleAverage_log_norm_sub_const_eq_posLog, norm_div, norm_neg,
    div_eq_inv_mul]
  exact log_max _ _ (norm_pos_iff.mpr ha) (norm_nonneg _)

/-- The numerator under the Cayley transformation and its denominator. -/
def cayleyLog (z v u : ℂ) : ℝ :=
  log ‖(z-v)*u+(z+v)‖ - log ‖u+1‖

theorem cayley_mean (z v : ℂ) :
    circleAverage (cayleyLog z v) 0 1 = log (max ‖z-v‖ ‖z+v‖) := by
  unfold cayleyLog
  rw [circleAverage_fun_sub (MeromorphicOn.circleIntegrable_log_norm
      (fun _ _ => by fun_prop)) (MeromorphicOn.circleIntegrable_log_norm
      (fun _ _ => by fun_prop)), affine_mean]
  simp

theorem max_shift (z v : ℂ) : max ‖v‖ ‖z‖ ≤ max ‖z-v‖ ‖z+v‖ := by
  have h₁ := norm_sub_le (z+v) (z-v)
  have h₂ := norm_add_le (z+v) (z-v)
  rw [show z+v-(z-v) = 2*v by ring, norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num] at h₁
  rw [show z+v+(z-v) = 2*z by ring, norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num] at h₂
  have ha := le_max_left ‖z-v‖ ‖z+v‖
  have hb := le_max_right ‖z-v‖ ‖z+v‖
  exact max_le (by linarith) (by linarith)

/-- Pairing the two square roots of a conjugate gives a uniform truncation,
even at a root or at the endpoint of the half-line. Take v = i y. -/
theorem paired_truncation (s r v : ℂ) (hv : v ≠ 0) :
    log (max (‖v‖^2) ‖s^2-r^2‖) ≤
    circleAverage (cayleyLog (s-r) v) 0 1 + circleAverage (cayleyLog (s+r) v) 0 1 := by
  have hn := norm_pos_iff.mpr hv
  have h₁ := max_shift (s-r) v
  have h₂ := max_shift (s+r) v
  have h₃ := (le_max_left ‖v‖ ‖s-r‖).trans h₁
  have h₄ := (le_max_left ‖v‖ ‖s+r‖).trans h₂
  rw [cayley_mean, cayley_mean, ← log_mul (hn.trans_le h₃).ne' (hn.trans_le h₄).ne']
  apply log_le_log (by positivity)
  rw [sq_sub_sq, norm_mul, mul_comm ‖s+r‖, sq]
  exact max_le (mul_le_mul h₃ h₄ hn.le (hn.le.trans h₃))
    (mul_le_mul ((le_max_right _ _).trans h₁) ((le_max_right _ _).trans h₂)
      (norm_nonneg _) (hn.le.trans h₃))

/-- Average energy of two circles. Each radius is strictly positive. -/
def pair (z w : ℂ) (r t : ℝ) : ℝ :=
  circleAverage (fun u => circleAverage (fun v => log ‖v-u‖) w t) z r

theorem pair_lower (z w : ℂ) (r t : ℝ) (hr : 0 < r) (ht : 0 < t) :
    log (max r ‖z-w‖) ≤ pair z w r t := by
  classical
  let g := fun u : ℂ => if u = w then log t else log ‖u-w‖
  have hg : (fun u => log ‖u-w‖) =ᶠ[codiscreteWithin (sphere z |r|)] g := by
    filter_upwards [compl_singleton_mem_codiscreteWithin w] with u hu
    exact (if_neg (show u ≠ w from hu)).symm
  have hc : Continuous (fun u => log (max t ‖w-u‖)) := by
    fun_prop (disch := intro; positivity)
  rw [← circle_potential _ _ _ hr, circleAverage_congr_codiscreteWithin hg hr.ne']
  unfold pair
  simp_rw [circle_potential _ _ t ht]
  apply circleAverage_mono (CircleIntegrable.congr_codiscreteWithin hg
    (circleIntegrable_log_norm_sub_const _)) hc.continuousOn.circleIntegrable'
  intro u _
  unfold g
  by_cases h : u = w
  · rw [if_pos h]
    exact log_le_log ht (le_max_left _ _)
  rw [if_neg h, norm_sub_rev w u]
  exact log_le_log (norm_pos_iff.mpr (sub_ne_zero.mpr h)) (le_max_right _ _)

theorem pair_self (z : ℂ) (r : ℝ) (hr : 0 < r) : pair z z r r = log r := by
  unfold pair
  apply circleAverage_const_on_circle
  intro u hu
  rw [circle_potential _ _ _ hr, norm_sub_rev]
  rw [mem_sphere_iff_norm, abs_of_pos hr] at hu
  rw [hu, max_self]

variable {ι : Type*}

def pairBlock (S R : Finset ℂ) (r t : ℝ) : ℝ :=
  ∑ z ∈ S, ∑ w ∈ R, pair z w r t

/-- Logarithmic form of the two arithmetic inputs. For disjoint root sets
the resultant is nonzero. On the diagonal one uses the discriminant. -/
def integralBlock (S R : Finset ℂ) (u v : ℝ) : Prop :=
  0 ≤ (∑ z ∈ S, ∑ w ∈ R, log ‖z-w‖) + u * R.card + v * S.card

open scoped Classical in
theorem block_pair_bound (S R : Finset ℂ) (r t u v : ℝ)
    (hr : 0 < r) (ht : 0 < t) (hh : S = R → r = t)
    (hraw : integralBlock S R u v)
    (hrel : S = R ∨ Disjoint S R) :
    -(∑ z ∈ S, if z ∈ R then log (1/r) else 0) ≤
      pairBlock S R r t + u * R.card + v * S.card := by
  have h (z : ℂ) (hz : z ∈ S) (w : ℂ) (hw : w ∈ R) :
      log ‖z-w‖ - (if z = w then log (1/r) else 0) ≤ pair z w r t := by
    by_cases he : z = w
    · subst w
      have eq : S = R := hrel.resolve_right (fun hd => Finset.disjoint_left.mp hd hz hw)
      rw [← hh eq]
      rw [pair_self _ _ hr, if_pos rfl, sub_self, norm_zero, log_zero, one_div, log_inv]
      linarith
    rw [if_neg he, sub_zero]
    exact (log_le_log (norm_pos_iff.mpr (sub_ne_zero.mpr he))
      (le_max_right r ‖z-w‖)).trans (pair_lower z w r t hr ht)
  have hb := Finset.sum_le_sum fun z hz => Finset.sum_le_sum fun w hw => h z hz w hw
  simp only [Finset.sum_sub_distrib, Finset.sum_ite_eq] at hb
  unfold integralBlock at hraw
  unfold pairBlock
  linarith

/-- Equation (9) of the manuscript for a finite weighted collection of root
sets and arbitrary smoothing radii. The resultant and discriminant lower
bounds are explicitly assumed in the form integralBlock. -/
theorem circle_energy (s : Finset ι) (S : ι → Finset ℂ)
    (a ell r : ι → ℝ) (hr : ∀ i ∈ s, 0 < r i) (ha : ∀ i ∈ s, 0 ≤ a i)
    (hdisj : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (S i) (S j))
    (hraw : ∀ i ∈ s, ∀ j ∈ s, integralBlock (S i) (S j) (ell i) (ell j)) :
    -(∑ i ∈ s, (a i)^2 * (S i).card * log (1/r i)) ≤
      (∑ i ∈ s, ∑ j ∈ s, a i * a j * pairBlock (S i) (S j) (r i) (r j)) +
      2 * (∑ i ∈ s, a i * (S i).card) * (∑ i ∈ s, a i * ell i) := by
  classical
  let d (i : ι) : ℝ := (S i).card
  let H (i : ι) := ell i
  have hb (i : ι) (hi : i ∈ s) (j : ι) (hj : j ∈ s) :
      (if i = j then -((a i)^2 * d i * log (1/r i)) else 0) ≤
        a i * a j * pairBlock (S i) (S j) (r i) (r j) + (a i * H i) * (a j * d j)
        + (a i * d i) * (a j * H j) := by
    have rel : S i = S j ∨ Disjoint (S i) (S j) := by
      by_cases h : i = j
      · exact Or.inl (congrArg S h)
      · exact Or.inr (hdisj i hi j hj h)
    have h : -(∑ z ∈ S i, if z ∈ S j then log (1/r i) else 0) ≤
        pairBlock (S i) (S j) (r i) (r j) + ell i * (S j).card + ell j * (S i).card := by
      by_cases he : (S i).Nonempty
      · apply block_pair_bound _ _ _ _ _ _ (hr i hi) (hr j hj) _ (hraw i hi j hj) rel
        intro eq
        by_cases e : i = j
        · exact congrArg r e
        obtain ⟨z,hz⟩ := he
        exact False.elim (Finset.disjoint_left.mp (hdisj i hi j hj e) hz (eq ▸ hz))
      · have h0 := hraw i hi j hj
        unfold integralBlock at h0
        simpa [pairBlock, Finset.not_nonempty_iff_eq_empty.mp he] using h0
    replace h := mul_le_mul_of_nonneg_left h (mul_nonneg (ha i hi) (ha j hj))
    by_cases hij : i = j
    · subst j
      rw [if_pos rfl]
      have hdiag : (∑ z ∈ S i, if z ∈ S i then log (1/r i) else 0) = d i * log (1/r i) := by
        calc
          _ = ∑ _z ∈ S i, log (1/r i) := Finset.sum_congr rfl fun _ hz => if_pos hz
          _ = _ := by simp [d]
      rw [hdiag] at h
      unfold H d at *
      linarith
    · rw [if_neg hij]
      have hoff : (∑ z ∈ S i, if z ∈ S j then log (1/r i) else 0) = 0 :=
        Finset.sum_eq_zero fun _ hz => if_neg (Finset.disjoint_left.mp (hdisj i hi j hj hij) hz)
      rw [hoff] at h
      unfold H d at *
      linarith
  have h := Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => hb i hi j hj
  simp only [Finset.sum_ite_eq, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul] at h
  have hs : (∑ i ∈ s, if i ∈ s then -((a i)^2 * d i * log (1/r i)) else 0) =
      -(∑ i ∈ s, (a i)^2 * d i * log (1/r i)) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun _ hi => if_pos hi
  rw [hs] at h
  change -(∑ i ∈ s, (a i)^2 * d i * log (1/r i)) ≤
    (∑ i ∈ s, ∑ j ∈ s, a i * a j * pairBlock (S i) (S j) (r i) (r j)) +
    2 * (∑ i ∈ s, a i * d i) * (∑ i ∈ s, a i * H i)
  linarith


#print axioms circle_energy
#print axioms pair_lower
#print axioms pair_self

#print axioms circle_potential
#print axioms paired_truncation
end TracePoisson

end

open Polynomial Finset
open scoped Classical

noncomputable section
namespace TraceRoots
abbrev P := Polynomial ℤ
def rootsOf (p : P) := (p.aroots ℂ).toFinset
def logLead (p : P) := Real.log ‖(p.leadingCoeff : ℂ)‖

lemma lc_ne {p : P} (hp : p ≠ 0) : (p.leadingCoeff : ℂ) ≠ 0 :=
  Int.cast_ne_zero.mpr (leadingCoeff_ne_zero.mpr hp)

lemma sum_roots {p : P} (hn : (p.aroots ℂ).Nodup) (f : ℂ → ℝ) :
    ∑ z ∈ rootsOf p, f z = ((p.aroots ℂ).map f).sum := by
  change (((p.aroots ℂ).toFinset.val).map f).sum = _
  rw [Multiset.toFinset_val, Multiset.dedup_eq_self.mpr hn]

lemma count_roots {p : P} (hn : (p.aroots ℂ).Nodup) : (rootsOf p).card = p.natDegree := by
  rw [rootsOf,Multiset.toFinset_card_of_nodup hn,aroots_def,
    ← (IsAlgClosed.splits _).natDegree_eq_card_roots,
    natDegree_map_eq_of_injective (FaithfulSMul.algebraMap_injective ℤ ℂ)]

lemma multilog (S : Multiset ℂ) (h : 0 ∉ S) :
    Real.log ‖S.prod‖ = (S.map fun z => Real.log ‖z‖).sum := by
  have hp : ‖S.prod‖ = (S.map fun z => ‖z‖).prod := by
    clear h
    induction S using Multiset.induction_on with
    | empty => simp
    | cons z s ih => simp [ih]
  have hh : ∀ t ∈ S.map (fun z => ‖z‖), t ≠ 0 := by
    intro t ht
    obtain ⟨z,hz,rfl⟩ := Multiset.mem_map.mp ht
    exact norm_ne_zero_iff.mpr (fun e => h (e ▸ hz))
  rw [hp,Real.log_multiset_prod hh,Multiset.map_map]
  rfl

lemma fact_eval (p : P) (z : ℂ) :
    aeval z p = (p.leadingCoeff : ℂ) * ((p.aroots ℂ).map fun w => z-w).prod := by
  let φ := algebraMap ℤ ℂ
  have h := (IsAlgClosed.splits (p.map φ)).eval_eq_prod_roots z
  rw [leadingCoeff_map_of_injective (FaithfulSMul.algebraMap_injective ℤ ℂ)] at h
  unfold φ at h
  rw [eval_map_algebraMap] at h
  exact h

lemma fact_deriv (p : P) (z : ℂ) (hz : z ∈ p.aroots ℂ) :
    aeval z (derivative p) =
    (p.leadingCoeff : ℂ) * (((p.aroots ℂ).erase z).map fun w => z-w).prod := by
  let φ := algebraMap ℤ ℂ
  have he : eval z (derivative (p.map φ)) =
      (p.map φ).leadingCoeff * ((((p.map φ).roots).erase z).map fun w => z-w).prod := by
    conv_lhs => rw [(IsAlgClosed.splits (p.map φ)).eq_prod_roots]
    rw [derivative_C_mul, eval_mul, eval_C, eval_multiset_prod_X_sub_C_derivative hz]
  rw [leadingCoeff_map_of_injective (FaithfulSMul.algebraMap_injective ℤ ℂ),
    derivative_map] at he
  unfold φ at he
  rw [eval_map_algebraMap] at he
  exact he

lemma lead_log_multiset (p : P) (hp : p ≠ 0) (z : ℂ) (S : Multiset ℂ) (hn : z ∉ S) :
    let b := (p.leadingCoeff : ℂ) * (S.map fun w => z-w).prod
    b ≠ 0 ∧ Real.log ‖b‖ = logLead p + (S.map fun w => Real.log ‖z-w‖).sum := by
  have hz : 0 ∉ S.map (fun w => z-w) := by
    intro h
    obtain ⟨w, hw, he⟩ := Multiset.mem_map.mp h
    exact hn ((sub_eq_zero.mp he).symm ▸ hw)
  dsimp only
  refine ⟨mul_ne_zero (lc_ne hp) (Multiset.prod_ne_zero hz), ?_⟩
  rw [norm_mul,Real.log_mul (norm_ne_zero_iff.mpr (lc_ne hp))
    (norm_ne_zero_iff.mpr (Multiset.prod_ne_zero hz)), multilog _ hz, Multiset.map_map]
  rfl

lemma log_eval {p : P} (hp : p ≠ 0) (hn : (p.aroots ℂ).Nodup)
    (z : ℂ) (hz : z ∉ rootsOf p) :
    aeval z p ≠ 0 ∧ Real.log ‖aeval z p‖ =
      logLead p + ∑ w ∈ rootsOf p, Real.log ‖z-w‖ := by
  rw [fact_eval,sum_roots hn]
  exact lead_log_multiset p hp z _ (by simpa [rootsOf] using hz)

lemma log_deriv {p : P} (hp : p ≠ 0) (hn : (p.aroots ℂ).Nodup)
    (z : ℂ) (hz : z ∈ rootsOf p) :
    aeval z (derivative p) ≠ 0 ∧ Real.log ‖aeval z (derivative p)‖ =
      logLead p + ∑ w ∈ rootsOf p, Real.log ‖z-w‖ := by
  have hz' : z ∈ p.aroots ℂ := by simpa [rootsOf] using hz
  rw [fact_deriv p z hz',sum_roots hn]
  have hh := lead_log_multiset p hp z ((p.aroots ℂ).erase z) hn.notMem_erase
  have he : ((p.aroots ℂ).map fun w => Real.log ‖z-w‖).sum =
      (((p.aroots ℂ).erase z).map fun w => Real.log ‖z-w‖).sum := by
    conv_lhs => rw [← Multiset.cons_erase hz']
    simp
  rw [he]
  exact hh

/-- Padding the second degree lets us use the same resultant bound for q
and for the derivative of p. No monicity hypothesis. -/
lemma resultant_bound (p q : P) (n : ℕ) (hdeg : q.natDegree ≤ n)
    (hp : p ≠ 0) (hn : (p.aroots ℂ).Nodup)
    (he : ∀ z ∈ rootsOf p, aeval z q ≠ 0) :
    0 ≤ (n:ℝ) * logLead p + ∑ z ∈ rootsOf p, Real.log ‖aeval z q‖ := by
  let S := (p.aroots ℂ).map (fun z => aeval z q)
  have hS : 0 ∉ S := by
    intro h
    obtain ⟨z,hz,heq⟩ := Multiset.mem_map.mp h
    exact he z (by simpa [rootsOf] using hz) heq
  let φ := algebraMap ℤ ℂ
  have hr := resultant_eq_prod_eval (p.map φ) (q.map φ) n
    (natDegree_map_le.trans hdeg) (IsAlgClosed.splits _)
  rw [natDegree_map_eq_of_injective (FaithfulSMul.algebraMap_injective ℤ ℂ),
    resultant_map_map, leadingCoeff_map_of_injective (FaithfulSMul.algebraMap_injective ℤ ℂ)] at hr
  unfold φ at hr
  simp only [eval_map_algebraMap] at hr
  have hidentity : ((resultant p q p.natDegree n : ℤ) : ℂ) = (p.leadingCoeff : ℂ)^n * S.prod := hr
  have hne : resultant p q p.natDegree n ≠ 0 := by
    apply (Int.cast_ne_zero (α := ℂ)).mp
    rw [hidentity]
    exact mul_ne_zero (pow_ne_zero _ (lc_ne hp)) (Multiset.prod_ne_zero hS)
  have hnorm : 1 ≤ ‖(p.leadingCoeff : ℂ)^n * S.prod‖ := by
    rw [← hidentity, Complex.norm_intCast]
    exact_mod_cast Int.one_le_abs hne
  have h := Real.log_nonneg hnorm
  rw [norm_mul, Real.log_mul (norm_ne_zero_iff.mpr (pow_ne_zero n (lc_ne hp)))
    (norm_ne_zero_iff.mpr (Multiset.prod_ne_zero hS)), norm_pow,Real.log_pow,
    multilog S hS] at h
  rw [sum_roots hn]
  simpa only [S, Multiset.map_map, Function.comp_def, logLead] using h


open TracePoisson

/-- The integral block inequality for distinct nonmonic factors. -/
theorem cross (p q : P) (hp : p ≠ 0) (hq : q ≠ 0)
    (hnp : (p.aroots ℂ).Nodup) (hnq : (q.aroots ℂ).Nodup)
    (hs : Disjoint (rootsOf p) (rootsOf q)) :
    integralBlock (rootsOf p) (rootsOf q) (logLead p) (logLead q) := by
  have he (z : ℂ) (hz : z ∈ rootsOf p) := log_eval hq hnq z (Finset.disjoint_left.mp hs hz)
  have hr := resultant_bound p q q.natDegree le_rfl hp hnp (fun z hz => (he z hz).1)
  have hsum := Finset.sum_congr (s₁ := rootsOf p) rfl (fun z hz => (he z hz).2)
  rw [hsum, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at hr
  unfold integralBlock
  rw [← count_roots hnq] at hr
  linarith

/-- The discriminant block via the degree-padded resultant with the derivative. -/
theorem diagonal (p : P) (hp : p ≠ 0) (hn : (p.aroots ℂ).Nodup) :
    integralBlock (rootsOf p) (rootsOf p) (logLead p) (logLead p) := by
  have hr := resultant_bound p (derivative p) p.natDegree
    ((natDegree_derivative_le p).trans (Nat.sub_le _ _)) hp hn
    (fun z hz => (log_deriv hp hn z hz).1)
  have hsum := Finset.sum_congr (s₁ := rootsOf p) rfl (fun z hz => (log_deriv hp hn z hz).2)
  rw [hsum,Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul, ← count_roots hn] at hr
  unfold integralBlock
  linarith

/-- Equation (9), for all finite families of nonzero squarefree integer
polynomials with disjoint complex root sets and arbitrary positive radii.
No monicity or real-root condition is required. -/
theorem algebraic_circle_energy (s : Finset P) (a r : P → ℝ)
    (hr : ∀ p ∈ s, 0 < r p) (ha : ∀ p ∈ s, 0 ≤ a p)
    (hp : ∀ p ∈ s, p ≠ 0) (hn : ∀ p ∈ s, (p.aroots ℂ).Nodup)
    (hs : ∀ p ∈ s, ∀ q ∈ s, p ≠ q → Disjoint (rootsOf p) (rootsOf q)) :
    -(∑ p ∈ s, (a p)^2 * (p.natDegree:ℝ) * Real.log (1/r p)) ≤
      (∑ p ∈ s, ∑ q ∈ s, a p * a q * pairBlock (rootsOf p) (rootsOf q) (r p) (r q)) +
      2 * (∑ p ∈ s, a p * (p.natDegree:ℝ)) * (∑ p ∈ s, a p * logLead p) := by
  have hraw (p : P) (hi : p ∈ s) (q : P) (hj : q ∈ s) :
      integralBlock (rootsOf p) (rootsOf q) (logLead p) (logLead q) := by
    by_cases e : p = q
    · subst q
      exact diagonal p (hp p hi) (hn p hi)
    exact cross p q (hp p hi) (hp q hj) (hn p hi) (hn q hj) (hs p hi q hj e)
  have h := circle_energy s rootsOf a logLead r hr ha hs hraw
  have h₁ : (∑ p ∈ s, (a p)^2 * ((rootsOf p).card:ℝ) * Real.log (1/r p)) =
      ∑ p ∈ s, (a p)^2 * (p.natDegree:ℝ) * Real.log (1/r p) := by
    exact Finset.sum_congr rfl fun p hi => by rw [count_roots (hn p hi)]
  have h₂ : (∑ p ∈ s, a p * ((rootsOf p).card:ℝ)) =
      ∑ p ∈ s, a p * (p.natDegree:ℝ) := by
    exact Finset.sum_congr rfl fun p hi => by rw [count_roots (hn p hi)]
  rw [h₁,h₂] at h
  exact h


/-- Truncated logarithm on the roots of an integer polynomial. -/
def truncated (p : P) (x : ℂ) (y : ℝ) : ℝ :=
  logLead p + ∑ z ∈ rootsOf p, Real.log (max (y^2) ‖x-z‖)

def regularValue (p : P) (x : ℂ) (y : ℝ) : ℝ :=
  if aeval x p = 0 then Real.log ‖aeval x (derivative p)‖ - 2 * Real.log (1/y)
  else Real.log ‖aeval x p‖

/-- A root of the target contributes its log derivative and exactly one
diagonal term. At all other points ordinary evaluation is a lower bound. -/
theorem regularValue_le (p : P) (hp : p ≠ 0) (hn : (p.aroots ℂ).Nodup)
    (x : ℂ) (y : ℝ) (_hy : 0 < y) :
    regularValue p x y ≤ truncated p x y := by
  have h (z : ℂ) :
      Real.log ‖x-z‖ - (if x = z then 2 * Real.log (1/y) else 0)
        ≤ Real.log (max (y^2) ‖x-z‖) := by
    by_cases e : x = z
    · subst z
      rw [if_pos rfl,sub_self,norm_zero,Real.log_zero,max_eq_left (sq_nonneg _),
        Real.log_pow,one_div,Real.log_inv]
      norm_num
    rw [if_neg e,sub_zero]
    exact Real.log_le_log (norm_pos_iff.mpr (sub_ne_zero.mpr e)) (le_max_right _ _)
  have hs := Finset.sum_le_sum (s := rootsOf p) (fun z _ => h z)
  rw [Finset.sum_sub_distrib, Finset.sum_ite_eq] at hs
  unfold regularValue truncated
  by_cases hx : x ∈ rootsOf p
  · have hz : aeval x p = 0 := (mem_aroots.mp (by simpa [rootsOf] using hx :
        x ∈ p.aroots ℂ)).2
    rw [if_pos hz, (log_deriv hp hn x hx).2]
    rw [if_pos hx] at hs
    linarith
  · obtain ⟨hz,he⟩ := log_eval hp hn x hx
    rw [if_neg hz, he]
    rw [if_neg hx] at hs
    linarith

/-- The finite regularized minorant used for exceptional polynomials. -/
theorem finite_regularization (A : Finset P) (a : P → ℝ) (b C : ℝ)
    (ha : ∀ p ∈ A, 0 ≤ a p)
    (hp : ∀ p ∈ A, p ≠ 0) (hn : ∀ p ∈ A, (p.aroots ℂ).Nodup)
    (h : ∀ (x y : ℝ), 0 ≤ x → 0 < y → y ≤ 1 →
      b + (∑ p ∈ A, a p * truncated p x y) ≤ x + C*y) :
    ∀ (x y : ℝ), 0 ≤ x → 0 < y → y ≤ 1 →
      b + (∑ p ∈ A, a p * regularValue p x y) ≤ x + C*y := by
  intro x y hx hy hy'
  apply le_trans _ (h x y hx hy hy')
  exact add_le_add le_rfl (Finset.sum_le_sum fun p hm =>
    mul_le_mul_of_nonneg_left (regularValue_le p (hp p hm) (hn p hm) x y hy) (ha p hm))

/-- After pairing the two Cayley averages at each square root, summing gives
the pointwise truncation from the upper estimate for their finite sum. -/
def mapped (p : P) (s v : ℂ) (r : ℂ → ℂ) : ℝ :=
  logLead p + ∑ z ∈ rootsOf p,
    (Real.circleAverage (cayleyLog (s-r z) v) 0 1 +
     Real.circleAverage (cayleyLog (s+r z) v) 0 1)

theorem finite_cayley (A : Finset P) (a : P → ℝ) (b B : ℝ)
    (ha : ∀ p ∈ A, 0 ≤ a p) (s v : ℂ) (hv : v ≠ 0)
    (r : ℂ → ℂ) (hr : ∀ z : ℂ, (r z)^2 = z)
    (h : b + (∑ p ∈ A, a p * mapped p s v r) ≤ B) :
    b + (∑ p ∈ A, a p * truncated p (s^2) ‖v‖) ≤ B := by
  apply le_trans _ h
  refine add_le_add le_rfl (Finset.sum_le_sum fun p hm =>
    mul_le_mul_of_nonneg_left ?_ (ha p hm))
  unfold truncated mapped
  refine add_le_add le_rfl (Finset.sum_le_sum fun z _ => ?_)
  have h₁ := paired_truncation s (r z) v hv
  rw [hr] at h₁
  exact h₁

#print axioms finite_regularization
#print axioms finite_cayley

#print axioms algebraic_circle_energy

#print axioms resultant_bound
#print axioms log_deriv
end TraceRoots
end

/-!
The exceptional-polynomial estimate, assuming regularized finite dual
bounds. The integer resultant and the diagonal derivative are handled
here. No estimate on the sizes of individual conjugates is assumed.
-/
noncomputable section
open Polynomial Finset
open scoped Classical
namespace TraceExceptions
abbrev Poly := Polynomial ℤ

structure Target (R : Poly) : Prop where
  monic : R.Monic
  irred : Irreducible R
  pos : 0 < R.natDegree
  real : ∀ z ∈ R.aroots ℂ, z = (z.re : ℂ) ∧ 0 ≤ z.re

variable {R P : Poly}

lemma divides (hR : Target R) {z : ℂ} (hz : z ∈ R.aroots ℂ)
    (hp : aeval z P = 0) : R ∣ P := by
  have he := (mem_aroots.mp hz).2
  have hi : IsIntegral ℤ z := ⟨R,hR.monic,he⟩
  have hm : minpoly ℤ z = R := eq_of_monic_of_associated (minpoly.monic hi) hR.monic
    ((minpoly.irreducible hi).associated_of_dvd hR.irred (minpoly.isIntegrallyClosed_dvd hi he))
  rw [← hm]
  exact minpoly.isIntegrallyClosed_dvd hi hp

lemma deriv_ne (hR : Target R) (z : ℂ) (hz : z ∈ R.aroots ℂ) :
    aeval z (derivative R) ≠ 0 := by
  intro h
  exact (natDegree_derivative_lt hR.pos.ne').not_ge
    (natDegree_le_of_dvd (divides hR hz h) (derivative_ne_zero.mpr hR.pos.ne'))

lemma eval_prod (hR : Target R) (P : Poly) :
    ((R.aroots ℂ).map (fun z => aeval z P)).prod =
      (resultant R P R.natDegree P.natDegree : ℤ) := by
  let φ := algebraMap ℤ ℂ
  have hφ : Function.Injective φ := FaithfulSMul.algebraMap_injective ℤ ℂ
  have h := resultant_eq_prod_eval (R.map φ) (P.map φ) P.natDegree
    natDegree_map_le (IsAlgClosed.splits _)
  rw [natDegree_map_eq_of_injective hφ, resultant_map_map, (hR.monic.map φ).leadingCoeff,
    one_pow,one_mul] at h
  unfold φ at h
  simp only [eval_map_algebraMap] at h
  exact h.symm

lemma normprod (s : Multiset ℂ) : ‖s.prod‖ = (s.map (fun z => ‖z‖)).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons z s ih => simp [ih]

lemma log_nonneg (hR : Target R) (P : Poly) (hp : ∀ z ∈ R.aroots ℂ, aeval z P ≠ 0) :
    0 ≤ ((R.aroots ℂ).map (fun z => Real.log ‖aeval z P‖)).sum := by
  let S := (R.aroots ℂ).map (fun z => aeval z P)
  have hn : 0 ∉ S := by
    intro h
    obtain ⟨z,hz,he⟩ := Multiset.mem_map.mp h
    exact hp z hz he
  have hne : resultant R P R.natDegree P.natDegree ≠ 0 := by
    intro h
    exact Multiset.prod_ne_zero hn (by unfold S; rw [eval_prod hR,h]; simp)
  have hnorm : 1 ≤ ‖S.prod‖ := by
    unfold S
    rw [eval_prod hR,Complex.norm_intCast]
    exact_mod_cast Int.one_le_abs hne
  have h : ∀ x ∈ S.map (fun z => ‖z‖), x ≠ 0 := by
    intro x hx
    obtain ⟨z,hz,rfl⟩ := Multiset.mem_map.mp hx
    exact norm_ne_zero_iff.mpr (fun e => hn (e ▸ hz))
  have hl := Real.log_nonneg hnorm
  rw [normprod,Real.log_multiset_prod h] at hl
  simpa only [S,Multiset.map_map, Function.comp_def] using hl

def value (P : Poly) (z : ℂ) (u : ℝ) : ℝ :=
  if aeval z P = 0 then Real.log ‖aeval z (derivative P)‖ - u
  else Real.log ‖aeval z P‖

lemma roots_card (R : Poly) : (R.aroots ℂ).card = R.natDegree := by
  rw [aroots_def, ← (IsAlgClosed.splits _).natDegree_eq_card_roots,
    natDegree_map_eq_of_injective (FaithfulSMul.algebraMap_injective ℤ ℂ)]

lemma sum_const_root (R : Poly) (c : ℝ) :
    ((R.aroots ℂ).map (fun _ => c)).sum = R.natDegree * c := by
  simp [Multiset.map_const', roots_card]

lemma value_lower (hR : Target R) (P : Poly) (hsep : R ≠ P → ¬ R ∣ P) (u : ℝ) :
    (if P = R then -(R.natDegree : ℝ) * u else 0) ≤
      ((R.aroots ℂ).map (fun z => value P z u)).sum := by
  by_cases e : P = R
  · subst P
    have he : ((R.aroots ℂ).map (fun z => value R z u)) =
        (R.aroots ℂ).map (fun z => Real.log ‖aeval z (derivative R)‖ + (-u)) := by
      refine Multiset.map_congr rfl fun z hz => ?_
      rw [value,if_pos (mem_aroots.mp hz).2,sub_eq_add_neg]
    rw [if_pos rfl,he,Multiset.sum_map_add,sum_const_root]
    linarith [log_nonneg hR _ (deriv_ne hR)]
  have hn : ∀ z ∈ R.aroots ℂ, aeval z P ≠ 0 :=
    fun _ hz he => hsep (Ne.symm e) (divides hR hz he)
  rw [if_neg e]
  refine (log_nonneg hR P hn).trans (Multiset.sum_map_le_sum_map _ _ ?_)
  intro z hz
  rw [value,if_neg (hn z hz)]


def trace (R : Poly) := ((R.aroots ℂ).map Complex.re).sum
def mean (R : Poly) : ℝ := trace R / R.natDegree

lemma interchange (s : Multiset ℂ) (A : Finset Poly) (v : Poly → ℂ → ℝ) :
    (s.map (fun z => ∑ P ∈ A, v P z)).sum =
    ∑ P ∈ A, (s.map (v P)).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons z s ih => simp [ih,Finset.sum_add_distrib]

/-- Regularized finite Smyth minorant. 'sep' fixes unit associates.
At a root of a factor the value used is log of the absolute derivative
minus 2 log(1/y). Other factors use the unmodified logarithm. -/
structure Minorant (A : Finset Poly) (a : Poly → ℝ) (b C : ℝ) : Prop where
  nn : ∀ P ∈ A, 0 ≤ a P
  sep : ∀ R : Poly, Target R → ∀ P ∈ A, R ≠ P → ¬ R ∣ P
  reg : ∀ (x y : ℝ), 0 ≤ x → 0 < y → y ≤ 1 →
    b + (∑ P ∈ A, a P * value P x (2 * Real.log (1/y))) ≤ x + C*y

variable {A : Finset Poly} {a : Poly → ℝ} {b C : ℝ}

theorem target_bound (h : Minorant A a b C) (hR : Target R) {y : ℝ}
    (hy : 0 < y) (hy' : y ≤ 1) :
    b - mean R ≤ C*y + (if R ∈ A then a R else 0) * (2*Real.log (1/y)) := by
  let u := 2 * Real.log (1/y)
  let S := R.aroots ℂ
  let v := fun (P : Poly) (z : ℂ) => a P * value P z u
  have hg : ∀ z ∈ S, b + (∑ P ∈ A, v P z) ≤ z.re + C*y := by
    intro z hz
    obtain ⟨eq,hn⟩ := hR.real z hz
    have h' := h.reg z.re y hn hy hy'
    rw [← eq] at h'
    exact h'
  have hu := Multiset.sum_map_le_sum_map _ _ hg
  rw [Multiset.sum_map_add, Multiset.sum_map_add,interchange] at hu
  unfold S at hu
  rw [sum_const_root,sum_const_root] at hu
  have hl (P : Poly) (hp : P ∈ A) :
      (if P = R then a P * (-(R.natDegree : ℝ) * u) else 0) ≤ (S.map (v P)).sum := by
    unfold v
    rw [Multiset.sum_map_mul_left]
    simpa only [mul_ite,mul_zero] using mul_le_mul_of_nonneg_left
      (value_lower hR P (h.sep R hR P hp) u) (h.nn P hp)
  have hh := Finset.sum_le_sum hl
  rw [Finset.sum_ite_eq'] at hh
  have hp : 0 < (R.natDegree : ℝ) := by exact_mod_cast hR.pos
  change (R.natDegree : ℝ)*b + (∑ P ∈ A, (S.map (v P)).sum) ≤
    trace R + R.natDegree * (C*y) at hu
  change b - trace R / R.natDegree ≤ C*y + (if R ∈ A then a R else 0) * u
  rw [sub_le_comm,le_div_iff₀ hp]
  split_ifs at hh ⊢ <;> linarith

/-- Finite exceptional-set bound, with a separate scale for every target.
The set B need not be assumed to be a subset of the auxiliary family. -/
theorem exceptional_sum (h : Minorant A a b C)
    (B : Finset Poly) (ht : ∀ R ∈ B, Target R) (δ y : Poly → ℝ)
    (hy : ∀ R ∈ B, 0 < y R ∧ y R < 1)
    (hgap : ∀ R ∈ B, δ R + C*y R ≤ b - mean R) :
    ∑ R ∈ B, (R.natDegree : ℝ)*δ R/(2*Real.log (1/y R)) ≤
    ∑ P ∈ A, (P.natDegree : ℝ)*a P := by
  have hi (R : Poly) (hr : R ∈ B) :
      (R.natDegree : ℝ)*δ R/(2*Real.log (1/y R)) ≤
        if R ∈ A then (R.natDegree : ℝ)*a R else 0 := by
    obtain ⟨h1,h2⟩ := hy R hr
    have hv := target_bound h (ht R hr) h1 h2.le
    have hp : 0 < 2*Real.log (1/y R) :=
      mul_pos (by norm_num) (Real.log_pos ((one_lt_div h1).mpr h2))
    rw [div_le_iff₀ hp]
    have hb : δ R ≤ (if R ∈ A then a R else 0) * (2*Real.log (1/y R)) := by
      linarith [hgap R hr]
    simpa only [mul_ite,mul_zero,ite_mul,zero_mul,mul_assoc] using
      mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg (α := ℝ) R.natDegree)
  refine (Finset.sum_le_sum hi).trans ?_
  rw [← Finset.sum_filter]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro R hr
    exact (mem_filter.mp hr).2
  · intro P hp _
    exact mul_nonneg (Nat.cast_nonneg _) (h.nn P hp)

#print axioms eval_prod
#print axioms log_nonneg
#print axioms target_bound
#print axioms exceptional_sum

/-- A short bridge from the pointwise uniform truncation (6) to the
regularized lower bound at roots of exceptional polynomials. -/
theorem minorant_of_truncation
    (ha : ∀ p ∈ A, 0 ≤ a p)
    (hp : ∀ p ∈ A, p ≠ 0) (hn : ∀ p ∈ A, (p.aroots ℂ).Nodup)
    (hsep : ∀ R : Poly, Target R → ∀ p ∈ A, R ≠ p → ¬ R ∣ p)
    (h : ∀ (x y : ℝ), 0 ≤ x → 0 < y → y ≤ 1 →
      b + (∑ p ∈ A, a p * TraceRoots.truncated p x y) ≤ x + C*y) :
    Minorant A a b C := by
  refine ⟨ha, hsep, ?_⟩
  exact TraceRoots.finite_regularization A a b C ha hp hn h

/-- Input to this theorem: the upper estimate for the Poisson average of
the finite dual sum after the Cayley transformation. The lower estimate
for this average, the derivative truncation and all resultants are proved. -/
theorem exceptional_from_cayley
    (ha : ∀ p ∈ A, 0 ≤ a p)
    (hp : ∀ p ∈ A, p ≠ 0) (hn : ∀ p ∈ A, (p.aroots ℂ).Nodup)
    (hsep : ∀ R : Poly, Target R → ∀ p ∈ A, R ≠ p → ¬ R ∣ p)
    (r : ℂ → ℂ) (hr : ∀ z : ℂ, (r z)^2 = z)
    (h : ∀ (x y : ℝ), 0 ≤ x → 0 < y → y ≤ 1 →
      b + (∑ p ∈ A, a p * TraceRoots.mapped p (Real.sqrt x) (y * Complex.I) r) ≤ x + C*y)
    (B : Finset Poly) (ht : ∀ R ∈ B, Target R) (δ y : Poly → ℝ)
    (hy : ∀ R ∈ B, 0 < y R ∧ y R < 1)
    (hgap : ∀ R ∈ B, δ R + C*y R ≤ b - mean R) :
    ∑ R ∈ B, (R.natDegree : ℝ)*δ R/(2*Real.log (1/y R)) ≤
    ∑ P ∈ A, (P.natDegree : ℝ)*a P := by
  refine exceptional_sum (minorant_of_truncation ha hp hn hsep ?_) B ht δ y hy hgap
  intro x t hx ht₁ ht₂
  have hv : (t:ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr ht₁.ne') Complex.I_ne_zero
  have hs : (Real.sqrt x : ℂ)^2 = (x : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt hx]
  have habs : ‖(t:ℂ) * Complex.I‖ = t := by
    rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs, abs_of_pos ht₁]
  have hm := TraceRoots.finite_cayley A a b (x+C*t) ha (Real.sqrt x) _ hv r hr (h x t hx ht₁ ht₂)
  rw [hs,habs] at hm
  exact hm

#print axioms minorant_of_truncation
#print axioms exceptional_from_cayley
end TraceExceptions
end



