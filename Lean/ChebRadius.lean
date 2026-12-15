import ChebValue

/-! A common circle avoiding an arbitrary finite list of poles.
The transformed radii larger than 4R are replaced by zero in the
arcsine test only. The conclusions refer to the original full list,
with all multiplicities. -/
noncomputable section
open Real Filter Finset MeasureTheory TraceArcsineFour ChebValue
open scoped Classical

namespace ChebRadius

variable {ι : Type*}

private lemma witness (s : Finset ι) (t b : ι → ℝ) (hb : ∀ i ∈ s, 0 ≤ b i) :
    ∃ x ∈ Set.Icc (0:ℝ) 4, (∀ i ∈ s, x ≠ t i) ∧
      0 ≤ ∑ i ∈ s, b i * log |x - t i| := by
  let f (i : ι) (x : ℝ) := b i * log |x - t i|
  let F (x : ℝ) := ∑ i ∈ s, f i x
  have hs : ∀ᵐ x : ℝ ∂law, ∀ i ∈ s, x ≠ t i := by
    refine (eventually_all_finset s).mpr fun i _ => ?_
    simp [ae_iff]
  have ht (i : ι) : Integrable (fun x : ℝ => log |x - t i|) law ∧
      0 ≤ ∫ x : ℝ, log |x - t i| ∂law := by
    simpa only [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] using
      linear_test (t i)
  have hi (i : ι) (_ : i ∈ s) : Integrable (f i) law := (ht i).1.const_mul _
  have hF : Integrable F law := integrable_finsetSum s hi
  have h₀ : 0 ≤ ∫ x, F x ∂law := by
    rw [show F = fun x => ∑ i ∈ s, f i x from rfl, integral_finsetSum s hi]
    refine sum_nonneg fun i hi' => ?_
    rw [show f i = fun x => b i * log |x - t i| from rfl, integral_const_mul]
    exact mul_nonneg (hb i hi') (ht i).2
  by_contra! h
  have hn : ∀ᵐ x ∂law, F x < 0 :=
    (law_bounds.and hs).mono fun x hx => h x hx.1 hx.2
  have hn' : 0 ≤ᵐ[law] (fun x => -F x) := hn.mono fun _ hx => neg_nonneg.mpr hx.le
  have hz : (∫ x, -F x ∂law) = 0 := by
    apply le_antisymm _ (integral_nonneg_of_ae hn')
    rw [integral_neg]
    exact neg_nonpos.mpr h₀
  obtain ⟨x,hx,he⟩ := (hn.and ((integral_eq_zero_iff_of_nonneg_ae hn' hF.neg).mp hz)).exists
  change -F x = 0 at he
  linarith

private def clip (R u : ℝ) := if u ≤ 4*R then (u-R)/(R/4) else 0

private lemma single {R x : ℝ} (hR : 1 ≤ R) (hx : x ∈ Set.Icc (0:ℝ) 4) (u : ℝ)
    (hn : x ≠ clip R u) :
    R + R/4*x ≠ u ∧
    log |x - clip R u| - log 16 ≤ log (|R + R/4*x - u| / max 1 u) := by
  have hp : 0 < R := one_pos.trans_le hR
  have hq : 0 < max 1 u := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hpos : 0 < |x - clip R u| := abs_pos.mpr (sub_ne_zero.mpr hn)
  have hl : |x - clip R u| / 16 ≤ |R + R/4*x - u| / max 1 u := by
    rw [div_le_div_iff₀ (by norm_num) hq]
    by_cases h : u ≤ 4*R
    · have he : R + R/4*x - u = R/4 * (x - clip R u) := by
        rw [clip,if_pos h]
        field_simp
        ring
      rw [he,abs_mul,abs_of_pos (show 0 < R/4 by positivity)]
      have hu : max 1 u ≤ 4*R := max_le (by linarith) h
      exact (mul_le_mul_of_nonneg_left hu hpos.le).trans_eq (by ring)
    · have he : R + R/4*x ≤ 2*R := by nlinarith [hx.2]
      rw [clip,if_neg h,sub_zero,abs_of_nonneg hx.1,
        max_eq_right (by linarith : 1 ≤ u),abs_of_neg (by linarith : R + R/4*x - u < 0)]
      nlinarith [hx.2]
  have hr : 0 < |R + R/4*x - u| / max 1 u :=
    lt_of_lt_of_le (div_pos hpos (by norm_num)) hl
  refine ⟨?_,?_⟩
  · intro he
    rw [he,sub_self,abs_zero,zero_div] at hr
    exact lt_irrefl _ hr
  rw [← log_div hpos.ne' (by norm_num)]
  exact log_le_log (by positivity) hl

/-- Weighted version, including zero weights and repetitions. -/
theorem exists_weighted (s : Finset ι) (w : ι → ℂ) (b : ι → ℝ)
    (hb : ∀ i ∈ s, 0 ≤ b i) {R : ℝ} (hR : 1 ≤ R) :
    ∃ r ∈ Set.Icc R (2*R), (∀ i ∈ s, r ≠ ‖w i‖) ∧
      -log 16 * (∑ i ∈ s, b i) ≤ ∑ i ∈ s, b i * log (|r - ‖w i‖| / max 1 ‖w i‖) := by
  obtain ⟨x,hx,hn,h₀⟩ := witness s (fun i => clip R ‖w i‖) b hb
  have he (i : ι) (hi : i ∈ s) := single hR hx ‖w i‖ (hn i hi)
  refine ⟨R + R/4*x,⟨?_,?_⟩,fun i hi => (he i hi).1,?_⟩
  · nlinarith [hx.1]
  · nlinarith [hx.2]
  have hu := sum_le_sum (s:=s) fun i hi =>
    mul_le_mul_of_nonneg_left (he i hi).2 (hb i hi)
  simp only [mul_sub,sum_sub_distrib,← sum_mul] at hu
  linarith

#print axioms exists_weighted

/-- Reverse triangle inequality transfers the radial estimate to every
point of the same circle. -/
theorem circle (s : Finset ι) (w : ι → ℂ) {r L : ℝ}
    (ha : ∀ i ∈ s, r ≠ ‖w i‖)
    (hl : L ≤ ∑ i ∈ s, log (|r - ‖w i‖| / max 1 ‖w i‖))
    (z : ℂ) (hz : ‖z‖ = r) :
    (∀ i ∈ s, z ≠ w i) ∧
    L ≤ ∑ i ∈ s, log (‖z-w i‖ / max 1 ‖w i‖) ∧
    exp L ≤ ∏ i ∈ s, (‖z-w i‖ / max 1 ‖w i‖) := by
  have hn (i : ι) (hi : i ∈ s) : z ≠ w i := fun he => ha i hi (hz.symm.trans (congrArg norm he))
  have hd (i : ι) : 0 < max 1 ‖w i‖ := one_pos.trans_le (le_max_left _ _)
  have hp (i : ι) (hi : i ∈ s) : 0 < ‖z-w i‖ / max 1 ‖w i‖ :=
    div_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (hn i hi))) (hd i)
  have hu : L ≤ ∑ i ∈ s, log (‖z-w i‖ / max 1 ‖w i‖) := by
    refine hl.trans (sum_le_sum fun i hi => ?_)
    apply log_le_log (div_pos (abs_pos.mpr (sub_ne_zero.mpr (ha i hi))) (hd i))
    rw [← hz]
    exact div_le_div_of_nonneg_right (abs_norm_sub_norm_le z (w i)) (hd i).le
  refine ⟨hn,hu,?_⟩
  rw [← le_log_iff_exp_le (prod_pos hp), Real.log_prod (fun i hi => (hp i hi).ne')]
  exact hu

/-- Uniform control on the entire circle. -/
theorem exists_radius (s : Finset ι) (w : ι → ℂ) {R : ℝ} (hR : 1 ≤ R) :
    ∃ r ∈ Set.Icc R (2*R), (∀ i ∈ s, r ≠ ‖w i‖) ∧
      -log 16 * s.card ≤ ∑ i ∈ s, log (|r - ‖w i‖| / max 1 ‖w i‖) ∧
      ∀ z : ℂ, ‖z‖ = r → (∀ i ∈ s, z ≠ w i) ∧
        -log 16 * s.card ≤ ∑ i ∈ s, log (‖z-w i‖ / max 1 ‖w i‖) ∧
        exp (-log 16 * s.card) ≤ ∏ i ∈ s, (‖z-w i‖ / max 1 ‖w i‖) := by
  obtain ⟨r,hr,ha,hl⟩ := exists_weighted s w (fun _ => 1) (fun _ _ => zero_le_one) hR
  simp only [one_mul,sum_const,nsmul_eq_mul,mul_one] at hl
  exact ⟨r,hr,ha,hl,circle s w ha hl⟩

lemma norm_normalized (s : Finset ι) (w : ι → ℂ) (z : ℂ) :
    ‖∏ i ∈ s, ((z-w i) / (max 1 ‖w i‖ : ℝ))‖ =
      ∏ i ∈ s, (‖z-w i‖ / max 1 ‖w i‖) := by
  rw [norm_prod]
  refine prod_congr rfl fun i _ => ?_
  rw [norm_div, Complex.norm_real,Real.norm_of_nonneg (by positivity)]

theorem exists_circle (s : Finset ι) (w : ι → ℂ) {R : ℝ} (hR : 1 ≤ R) :
    ∃ r ∈ Set.Icc R (2*R), (∀ i ∈ s, r ≠ ‖w i‖) ∧
      ∀ z : ℂ, ‖z‖ = r →
        exp (-log 16 * s.card) ≤ ‖∏ i ∈ s, ((z-w i) / (max 1 ‖w i‖ : ℝ))‖ := by
  obtain ⟨r,hr,ha,_,h⟩ := exists_radius s w hR
  refine ⟨r,hr,ha,fun z hz => ?_⟩
  rw [norm_normalized]
  exact (h z hz).2.2

#print axioms circle
#print axioms exists_radius
#print axioms exists_circle

end ChebRadius
