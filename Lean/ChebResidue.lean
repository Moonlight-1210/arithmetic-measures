import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Tactic.Ring
/-!
An exact circle-average identity for weighted logarithmic derivatives.
Coincident poles are allowed, provided none lies on the chosen circle.
The subtracted analytic function can in particular be the derivative of
an entire external field. No sign assumption on the real weights is needed.
-/
noncomputable section
open Real Filter Metric
open scoped Classical
namespace ChebResidue

variable {ι : Type*} {r : ℝ}

lemma pole_cont (u w : ℂ) (hw : ‖w‖ ≠ r) :
    ContinuousOn (fun z : ℂ => z * (u / (z-w))) (sphere 0 r) := by
  have hn (z : ℂ) (hz : z ∈ sphere (0:ℂ) r) : z-w ≠ 0 := by
    intro he
    rw [sub_eq_zero] at he
    exact hw (by simpa [mem_sphere_iff_norm,he] using hz)
  exact continuousOn_id.mul (continuousOn_const.div (continuousOn_id.sub continuousOn_const) hn)

lemma pole_average (u w : ℂ) (hr : 0 < r) (hw : ‖w‖ ≠ r) :
    circleAverage (fun z : ℂ => z * (u / (z-w))) 0 r =
      if ‖w‖ < r then u else 0 := by
  rcases lt_or_gt_of_ne hw with hin | hout
  · rw [if_pos hin]
    have hm : w ∈ ball (0:ℂ) |r| := by
      simpa [mem_ball_iff_norm,abs_of_pos hr] using hin
    have he := (diffContOnCl_const (𝕜:=ℂ) (c:=u)
      (s:=ball (0:ℂ) |r|)).circleAverage_smul_div (R:=r) hm
    refine Eq.trans (congrArg (fun f : ℂ → ℂ => circleAverage f 0 r) ?_) he
    ext z
    simp only [sub_zero,smul_eq_mul,div_eq_mul_inv]
    ring
  rw [if_neg hout.not_gt]
  have hn (z : ℂ) (hz : z ∈ closedBall (0:ℂ) r) : z-w ≠ 0 := by
    intro he
    rw [sub_eq_zero] at he
    exact hout.not_ge (by simpa [mem_closedBall_iff_norm,he] using hz)
  have hf : DiffContOnCl ℂ (fun z : ℂ => z * (u / (z-w))) (ball 0 |r|) := by
    rw [abs_of_pos hr]
    constructor
    · exact differentiableOn_id.mul
        ((differentiableOn_const u).div (differentiableOn_id.sub (differentiableOn_const w))
          (fun z hz => hn z (ball_subset_closedBall hz)))
    rw [closure_ball _ hr.ne']
    exact continuousOn_id.mul (continuousOn_const.div (continuousOn_id.sub continuousOn_const) hn)
  rw [hf.circleAverage,zero_mul]

lemma analytic_product (hr : 0 < r) (g : ℂ → ℂ)
    (hg : DiffContOnCl ℂ g (ball 0 r)) :
    ContinuousOn (fun z => z * g z) (sphere 0 r) ∧
    circleAverage (fun z => z * g z) 0 r = 0 := by
  have hf : DiffContOnCl ℂ (fun z => z * g z) (ball 0 r) :=
    ⟨differentiableOn_id.mul hg.1,continuousOn_id.mul hg.2⟩
  have hc := hf.2
  rw [closure_ball _ hr.ne'] at hc
  refine ⟨hc.mono sphere_subset_closedBall,?_⟩
  have hu : DiffContOnCl ℂ (fun z => z * g z) (ball 0 |r|) := by
    rwa [abs_of_pos hr]
  rw [hu.circleAverage,zero_mul]

theorem mean_sub (s : Finset ι) (w u : ι → ℂ) (hr : 0 < r)
    (hw : ∀ i ∈ s, ‖w i‖ ≠ r) (g : ℂ → ℂ) (hg : DiffContOnCl ℂ g (ball 0 r)) :
    ContinuousOn (fun z => z * ((∑ i ∈ s, u i/(z-w i)) - g z)) (sphere 0 r) ∧
    circleAverage (fun z => z * ((∑ i ∈ s, u i/(z-w i)) - g z)) 0 r =
      ∑ i ∈ s.filter (fun i => ‖w i‖ < r), u i := by
  let f := fun i (z : ℂ) => z * (u i/(z-w i))
  have hf (i : ι) (hi : i ∈ s) : ContinuousOn (f i) (sphere 0 r) :=
    pole_cont _ _ (hw i hi)
  have hs := continuousOn_finsetSum s hf
  obtain ⟨hc,he⟩ := analytic_product hr g hg
  have hh : (fun z => z * ((∑ i ∈ s, u i/(z-w i)) - g z)) =
      fun z => (∑ i ∈ s, f i z) - z * g z := by
    funext z
    rw [mul_sub,Finset.mul_sum]
  rw [hh]
  refine ⟨hs.sub hc,?_⟩
  rw [circleAverage_fun_sub (hs.circleIntegrable hr.le) (hc.circleIntegrable hr.le),
    he,sub_zero,circleAverage_fun_sum (f:=f)
      (fun i hi => (hf i hi).circleIntegrable hr.le),Finset.sum_filter]
  exact Finset.sum_congr rfl fun i hi => pole_average _ _ hr (hw i hi)

lemma anchor_re {f : ℂ → ℂ} (hr : 0 < r) (hc : ContinuousOn f (sphere 0 r)) :
    ∃ z : ℂ, ‖z‖ = r ∧ (circleAverage f 0 r).re ≤ (f z).re := by
  have hf : ContinuousOn (Complex.reCLM ∘ f) (sphere 0 r) :=
    Complex.continuous_re.comp_continuousOn hc
  obtain ⟨z,hz,hm⟩ := (isCompact_sphere (0:ℂ) r).exists_isMaxOn
    (NormedSpace.sphere_nonempty.mpr hr.le) hf
  refine ⟨z,by simpa [mem_sphere_iff_norm] using hz,?_⟩
  have hh := circleAverage_mono_on_of_le_circle (hf.circleIntegrable hr.le)
    (a:=(f z).re) (fun x hx => hm (by rwa [abs_of_pos hr] at hx))
  rw [Complex.reCLM.circleAverage_comp_comm (hc.circleIntegrable hr.le)] at hh
  exact hh

theorem anchor_sub (s : Finset ι) (w : ι → ℂ) (a : ι → ℝ) (hr : 0 < r)
    (hw : ∀ i ∈ s, ‖w i‖ ≠ r) (g : ℂ → ℂ) (hg : DiffContOnCl ℂ g (ball 0 r)) :
    ∃ z : ℂ, ‖z‖ = r ∧ (∑ i ∈ s.filter (fun i => ‖w i‖ < r), a i) ≤
      ‖z * ((∑ i ∈ s, (a i:ℂ)/(z-w i)) - g z)‖ := by
  obtain ⟨hc,he⟩ := mean_sub s w (fun i => a i) hr hw g hg
  obtain ⟨z,hz,hl⟩ := anchor_re hr hc
  rw [he,← Complex.ofReal_sum,Complex.ofReal_re] at hl
  exact ⟨z,hz,hl.trans (Complex.re_le_norm _)⟩

theorem anchor (s : Finset ι) (w : ι → ℂ) (a : ι → ℝ) (hr : 0 < r)
    (hw : ∀ i ∈ s, ‖w i‖ ≠ r) :
    ∃ z : ℂ, ‖z‖ = r ∧ (∑ i ∈ s.filter (fun i => ‖w i‖ < r), a i) ≤
      ‖z * (∑ i ∈ s, (a i:ℂ)/(z-w i))‖ := by
  simpa using anchor_sub s w a hr hw (fun _ => 0) diffContOnCl_const

#print axioms pole_average
#print axioms mean_sub
#print axioms anchor_sub
#print axioms anchor
end ChebResidue
end
