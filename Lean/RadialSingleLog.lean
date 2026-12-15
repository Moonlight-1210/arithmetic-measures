import RadialDepth
import RadialWindow
import RadialControl

/-! A single logarithm in the degree below the threshold and in an
exponentially small window above it. A large discriminant or disk
defect pays the entire diagonal charge at depth sqrt(d). -/
noncomputable section
open Real TraceRoots TraceNormalize ChebUnit SweepLimit RadialRefund
open RadialDepth RadialObjective SweepHeight
namespace RadialSingleLog

variable {F : ℂ → ℂ} {C : ℝ} {R : P}

theorem paid (hc : RadialControl.Strong F C) (hR : Factor R)
    (hd : 4 ≤ (R.natDegree:ℝ))
    (hB : RadialEnergy.L (r R.natDegree) / R.natDegree ≤ rebate R)
    (he : score F R ≤ value F + exp (-sqrt R.natDegree)) :
    objective F (row (r R.natDegree) R) (H R + cost (r R.natDegree) R) ≤
      value F + (C+3)*exp (-sqrt R.natDegree) := by
  obtain ⟨hr,hr1⟩ := radius hd
  have hu : cost (r R.natDegree) R ≤ 2*exp (-sqrt R.natDegree) := by
    rw [cost,max_eq_left (sub_nonpos.mpr hB),zero_sub]
    exact price hd
  have hg : 1-r R.natDegree = exp (-sqrt R.natDegree) := by unfold r; ring
  apply (hc.2 R hR _ hr hr1).trans
  rw [hg]
  linarith

theorem bound (hF : Differentiable ℂ F) :
    ∃ K D : ℝ, 0 < K ∧ 4 ≤ D ∧ ∀ R : P, Factor R → D ≤ (R.natDegree:ℝ) →
      score F R ≤ value F + exp (-sqrt R.natDegree) →
      rebate R ≤ K / log R.natDegree := by
  obtain ⟨C,hc⟩ := RadialControl.strong hF
  obtain ⟨A,δ₀,hA,h₀,hq⟩ := quantitative hF
  obtain ⟨D,hD,hw⟩ := RadialWindow.window hc.1 h₀
  refine ⟨8+4*A,D,by positivity,hD,?_⟩
  intro R hR hd he
  have hd' := hD.trans hd
  have hp : 0 < log R.natDegree := log_pos (by linarith)
  rw [add_div]
  by_cases hB : RadialEnergy.L (r R.natDegree) / R.natDegree ≤ rebate R
  · obtain ⟨hr,hr1⟩ := radius hd'
    obtain ⟨hs,hl⟩ := hw _ hd
    have hδ := hc.1
    have hh := ((hq _ (by positivity) hs).2 _ _ (RadialRefund.feasible hR hr hr1)
      (paid hc hR hd' hB he)).2
    have hm := (RadialRefund.gain hR hr hr1).trans (hh.trans
      (RadialWindow.rate hA.le hd' hl))
    rw [abs_of_nonneg (sub_nonneg.mpr hB)] at hm
    linarith [charge hd',div_nonneg (difference hd') (ChebOrbit.pos hR).le]
  exact (le_of_not_ge hB).trans ((charge hd').trans (le_add_of_nonneg_right (by positivity)))

theorem expanded (hF : Differentiable ℂ F) :
    ∃ K D : ℝ, 0 < K ∧ 4 ≤ D ∧ ∀ R : P, Factor R → D ≤ (R.natDegree:ℝ) →
    score F R ≤ value F + exp (-sqrt R.natDegree) →
    (log |(R.discr:ℝ)| + 2*logLead R) / (R.natDegree:ℝ)^2 + loss R^2 / 8 ≤
      K / log R.natDegree := bound hF

#print axioms paid
#print axioms bound
#print axioms expanded
end RadialSingleLog
