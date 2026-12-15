import ChebHeight
import ChebFactors
import ChebSample

/-! From an interval upper bound on a polynomial field to a common
sampling radius for every sublist of mass at least one half. All radii
depend only on the interval and the bound on the full field. -/
noncomputable section
open Real Polynomial Finset TraceRoots TraceMajorant ChebFactors TraceOsc
open scoped Classical

namespace ChebMass

variable {x y M : ℝ} {A Bn : Finset P} {a : P → ℝ}

def bound (x y M : ℝ) : ℝ :=
  1 + |x| + 8*((y-x)/4) + M - log ((y-x)/4)

def radius (x y M : ℝ) : ℝ :=
  max (2 + |x| + |y|) (exp (4 * bound x y M))

lemma radius_gt (x y M : ℝ) : 1 < radius x y M :=
  lt_of_lt_of_le (by linarith [abs_nonneg x,abs_nonneg y] : 1 < 2 + |x| + |y|)
    (le_max_left _ _)

lemma radius_one (x y M : ℝ) : 1 ≤ radius x y M := (radius_gt _ _ _).le

lemma contains {t : ℝ} (ht : t ∈ Set.Icc x y) : |t| ≤ radius x y M := by
  refine le_trans ?_ (le_max_left _ _)
  exact abs_le.mpr ⟨by linarith [ht.1,neg_le_abs x,abs_nonneg y],
    by linarith [ht.2,le_abs_self y,abs_nonneg x]⟩

lemma log_radius (x y M : ℝ) : 4 * bound x y M ≤ log (radius x y M) :=
  (le_log_iff_exp_le (one_pos.trans (radius_gt _ _ _))).mpr (le_max_right _ _)

lemma single_cost (x : ℝ) {r : ℝ} (hr : 0 < r) (z : ℂ) :
    log (max 1 ‖z‖) ≤ (1 + |x| + 8*r) + ChebHeight.cost (ChebHeight.scale x r z) := by
  let u := max 1 (‖ChebHeight.scale x r z‖/8)
  have hu : 1 ≤ u := le_max_left _ _
  have hp : 0 < u := one_pos.trans_le hu
  have h₀ : 0 < 1 + |x| + 8*r := by positivity
  have hs : ‖z-x‖ ≤ 8*r*u := by
    have h : ‖ChebHeight.scale x r z‖/8 ≤ u := le_max_right _ _
    rw [ChebHeight.scale, norm_div,Complex.norm_real,Real.norm_of_nonneg hr.le,
      div_le_iff₀ (by norm_num),div_le_iff₀ hr] at h
    exact h.trans_eq (by ring)
  have hz : ‖z‖ ≤ 8*r*u + |x| := by
    have hh := norm_le_norm_sub_add z (x:ℂ)
    rw [Complex.norm_real,Real.norm_eq_abs] at hh
    exact hh.trans (add_le_add_left hs _)
  have hm : max 1 ‖z‖ ≤ (1 + |x| + 8*r)*u := by
    apply max_le
    · exact one_le_mul_of_one_le_of_one_le (by linarith [abs_nonneg x]) hu
    · linarith [le_mul_of_one_le_right (abs_nonneg x) hu]
  have hl := Real.log_le_log (show 0 < max 1 ‖z‖ by positivity) hm
  rw [log_mul h₀.ne' hp.ne'] at hl
  rw [ChebHeight.cost, posLog_eq_log_max_one (by positivity)]
  exact hl.trans (add_le_add_left (log_le_self h₀.le) _)

lemma block_cost (x : ℝ) {r : ℝ} (hr : 0 < r) {p : P}
    (hp : p ≠ 0) (hn : (p.aroots ℂ).Nodup) :
    ∑ z ∈ rootsOf p, log (max 1 ‖z‖) ≤
      (p.natDegree:ℝ) * (1+|x|+8*r) + ChebHeight.height x r p := by
  have hu := sum_le_sum (s:=rootsOf p) fun z _ => single_cost x hr z
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,count_roots hn] at hu
  apply hu.trans
  apply add_le_add_right
  refine le_trans ?_ (le_add_of_nonneg_left (TraceArcsine.lead_nonneg hp))
  apply le_of_eq
  change (((p.aroots ℂ).toFinset.val).map
    (fun z => ChebHeight.cost (ChebHeight.scale x r z))).sum =
      ((ChebHeight.zeros x r p).map ChebHeight.cost).sum
  rw [Multiset.toFinset_val, Multiset.dedup_eq_self.mpr hn, ChebHeight.zeros,Multiset.map_map]
  rfl

lemma points_mass (hn : ∀ p ∈ Bn, (p.aroots ℂ).Nodup) (a : P → ℝ) :
    (∑ i ∈ points Bn, a i.1) = mass Bn a := by
  rw [points,sum_sigma,mass]
  refine sum_congr rfl fun p hp => ?_
  change (∑ _z ∈ rootsOf p, a p) = _
  rw [sum_const,nsmul_eq_mul,count_roots (hn p hp),mul_comm]

/-- The logarithmic root moment includes every root of every retained
polynomial. Distinct polynomials may have common roots. -/
theorem moment (hxy : x < y)
    (hp : ∀ p ∈ A, p ≠ 0) (hn : ∀ p ∈ A, (p.aroots ℂ).Nodup)
    (ha : ∀ p ∈ A, 0 ≤ a p) (hm : mass A a = 1)
    (hu : ∀ t ∈ Set.Icc x y, regular A t → field A a t ≤ M) (hs : Bn ⊆ A) :
    ∑ i ∈ points Bn, a i.1 * log (max 1 ‖i.2‖) ≤ bound x y M := by
  let r := (y-x)/4
  have hr : 0 < r := div_pos (sub_pos.mpr hxy) (by norm_num)
  have hheight : (∑ p ∈ A, a p * ChebHeight.height x r p) + mass A a * log r ≤ M := by
    refine ChebHeight.weighted (a:=x) hr A id a hp ha ?_
    rw [show x + 4*r = y by unfold r; ring]
    exact hu
  rw [hm,one_mul] at hheight
  rw [points,sum_sigma]
  have hsub : (∑ p ∈ Bn, ∑ z ∈ rootsOf p, a p * log (max 1 ‖z‖)) ≤
      ∑ p ∈ A, ∑ z ∈ rootsOf p, a p * log (max 1 ‖z‖) :=
    sum_le_sum_of_subset_of_nonneg hs fun p h _ => sum_nonneg fun z _ =>
      mul_nonneg (ha _ h) (log_nonneg (le_max_left _ _))
  apply hsub.trans
  have he (p : P) (h : p ∈ A) :
      (∑ z ∈ rootsOf p, a p * log (max 1 ‖z‖)) ≤
      (a p * p.natDegree) * (1+|x|+8*r) + a p * ChebHeight.height x r p := by
    rw [← Finset.mul_sum,mul_assoc,← mul_add]
    exact mul_le_mul_of_nonneg_left (block_cost x hr (hp p h) (hn p h)) (ha p h)
  apply (sum_le_sum he).trans
  rw [sum_add_distrib,← sum_mul,← mass,hm,one_mul]
  change _ ≤ 1 + |x| + 8*r + M - log r
  linarith

#print axioms single_cost
#print axioms block_cost
#print axioms moment

lemma points_nonneg (ha : ∀ p ∈ A, 0 ≤ a p) (hs : Bn ⊆ A) :
    ∀ i ∈ points Bn, 0 ≤ a i.1 :=
  fun i hi => ha i.1 (hs (mem_sigma.mp hi).1)

/-- The same radius captures a quarter of the mass for all sublists
having at least half the original mass. The open disk permits poles on
its boundary without changing the conclusion. -/
theorem local_mass (hxy : x < y)
    (hp : ∀ p ∈ A, p ≠ 0) (hn : ∀ p ∈ A, (p.aroots ℂ).Nodup)
    (ha : ∀ p ∈ A, 0 ≤ a p) (hm : mass A a = 1)
    (hu : ∀ t ∈ Set.Icc x y, regular A t → field A a t ≤ M)
    (hs : Bn ⊆ A) (hb : (1:ℝ)/2 ≤ mass Bn a) :
    (1:ℝ)/4 ≤ ∑ i ∈ (points Bn).filter (fun i => ‖i.2‖ < radius x y M), a i.1 := by
  refine ChebSample.mass_of_height (s:=points Bn) (w:=fun i => i.2) (a:=fun i => a i.1)
    (points_nonneg ha hs) ?_ (moment hxy hp hn ha hm hu hs)
    (radius_gt _ _ _) (log_radius _ _ _)
  exact hb.trans_eq (points_mass (fun p h => hn p (hs h)) a).symm

/-- Direct interface to the analytic small-value estimate. -/
theorem sample (hxy : x < y)
    (hp : ∀ p ∈ A, p ≠ 0) (hn : ∀ p ∈ A, (p.aroots ℂ).Nodup)
    (ha : ∀ p ∈ A, 0 ≤ a p) (hm : mass A a = 1)
    (hu : ∀ t ∈ Set.Icc x y, regular A t → field A a t ≤ M)
    (hs : Bn ⊆ A) (hb : (1:ℝ)/2 ≤ mass Bn a) (G : ℂ[X]) :
    ChebAnchor.Sample (points Bn) (fun i => i.2) (fun i => a i.1) G (radius x y M) :=
  ChebSample.local_mass (points_nonneg ha hs) (radius_one _ _ _)
    (local_mass hxy hp hn ha hm hu hs hb)

#print axioms local_mass
#print axioms sample

end ChebMass
