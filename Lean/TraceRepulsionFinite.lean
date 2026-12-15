import TraceRepulsionKernel

noncomputable section
open MeasureTheory Filter Polynomial TraceRoots TraceExceptions TraceNormalize TraceEmpirical
open Real SmithEnergy
open scoped Classical ENNReal Topology
namespace TraceRepulsion

/-- Ordered pair statistic. For equal polynomials all diagonal entries are zero. -/
def pair (R S : P) : ℝ :=
  (∑ z ∈ rootsOf R, ∑ w ∈ rootsOf S, log ‖z-w‖) /
    ((R.natDegree : ℝ) * S.natDegree)

variable {R S : P}

lemma monic_log (hR : Target R) : logLead R = 0 := by
  simp [logLead,hR.monic.leadingCoeff]

lemma pair_nn (hR : Target R) (hS : Target S) : 0 ≤ pair R S := by
  have hr := Factor.target hR
  have hs := Factor.target hS
  have hi : TracePoisson.integralBlock (rootsOf R) (rootsOf S) (logLead R) (logLead S) := by
    by_cases h : R = S
    · subst S
      exact diagonal R hR.monic.ne_zero hr.simple
    exact cross R S hR.monic.ne_zero hS.monic.ne_zero hr.simple hs.simple (hr.disjoint hs h)
  exact div_nonneg (by simpa [TracePoisson.integralBlock,monic_log hR,monic_log hS] using hi)
    (by positivity)

lemma resultant_log (hR : Target R) (q : P)
    (hn : ∀ z ∈ rootsOf R, aeval z q ≠ 0) :
    log |((resultant R q R.natDegree q.natDegree : ℤ) : ℝ)| =
      ∑ z ∈ rootsOf R, log ‖aeval z q‖ := by
  have hz : 0 ∉ (R.aroots ℂ).map (fun z => aeval z q) := by
    intro h
    obtain ⟨z,hz,he⟩ := Multiset.mem_map.mp h
    exact hn z (by simpa [rootsOf] using hz) he
  have he := multilog _ hz
  rw [eval_prod hR,Complex.norm_intCast,Multiset.map_map] at he
  rw [sum_roots (Factor.target hR).simple]
  exact he

theorem pair_resultant (hR : Target R) (hS : Target S) (hne : R ≠ S) :
    pair R S = log |((resultant R S R.natDegree S.natDegree : ℤ) : ℝ)| /
      ((R.natDegree : ℝ) * S.natDegree) := by
  have hd := (Factor.target hR).disjoint (Factor.target hS) hne
  have he (z : ℂ) (hz : z ∈ rootsOf R) := log_eval hS.monic.ne_zero
    (Factor.target hS).simple z (Finset.disjoint_left.mp hd hz)
  rw [pair,resultant_log hR S (fun z hz => (he z hz).1)]
  congr 1
  exact Finset.sum_congr rfl fun z hz => by rw [(he z hz).2,monic_log hS,zero_add]

theorem pair_discr (hR : Target R) :
    pair R R = log |(R.discr : ℝ)| / (R.natDegree : ℝ)^2 := by
  have he (z : ℂ) (hz : z ∈ rootsOf R) := log_deriv hR.monic.ne_zero
    (Factor.target hR).simple z hz
  have hr := resultant_log hR (derivative R) (fun z hz => (he z hz).1)
  rw [natDegree_derivative, resultant_deriv (natDegree_pos_iff_degree_pos.mp hR.pos),
    hR.monic.leadingCoeff,mul_one,Int.cast_mul,Int.cast_pow,Int.cast_neg,Int.cast_one,
    abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul] at hr
  rw [pair,hr,pow_two]
  congr 1
  exact Finset.sum_congr rfl fun z hz => by rw [(he z hz).2,monic_log hR,zero_add]

lemma pair_int (hR : Target R) (hS : Target S) :
    Integrable (fun p : ℝ×ℝ => log |p.1-p.2|)
      ((law R hR : Measure ℝ).prod (law S hS : Measure ℝ)) := by
  have hm : Measurable (fun p : ℝ×ℝ => log |p.1-p.2|) := by fun_prop
  exact (integrable_prod_iff hm.aestronglyMeasurable).mpr
    ⟨Eventually.of_forall fun _ => law_integrable hS _,law_integrable hR _⟩

lemma law_sum (hR : Target R) (f : ℝ → ℝ) :
    (∫ x : ℝ, f x ∂(law R hR : Measure ℝ)) = (∑ z ∈ rootsOf R, f z.re) / R.natDegree := by
  rw [law_integral hR,sum_roots (Factor.target hR).simple]

theorem pair_integral (hR : Target R) (hS : Target S) :
    (∫ p : ℝ×ℝ, log |p.1-p.2| ∂(law R hR : Measure ℝ).prod (law S hS : Measure ℝ)) =
      pair R S := by
  rw [integral_prod _ (pair_int hR hS),law_sum hR,pair]
  simp_rw [law_sum hS]
  rw [← Finset.sum_div,div_div,mul_comm (S.natDegree : ℝ)]
  congr 1
  refine Finset.sum_congr rfl fun z hz => Finset.sum_congr rfl fun w hw => ?_
  have h₁ := (hR.real z (by simpa [rootsOf] using hz)).1
  have h₂ := (hS.real w (by simpa [rootsOf] using hw)).1
  rw [show z - w = ((z.re-w.re:ℝ) : ℂ) by rw [Complex.ofReal_sub,←h₁,←h₂],
    Complex.norm_real,Real.norm_eq_abs]

theorem pair_cut (hR : Target R) (hS : Target S) (N : ℕ) :
    2 * pair R S + (∫ p, cut N p ∂(law R hR : Measure ℝ).prod (law S hS : Measure ℝ)) ≤
      (∫ x, a x ∂(law R hR : Measure ℝ)) + (∫ x, a x ∂(law S hS : Measure ℝ)) := by
  have h₁ := (law_integrable hR a).comp_fst (law S hS : Measure ℝ)
  have h₂ := (law_integrable hS a).comp_snd (law R hR : Measure ℝ)
  have h₃ := pair_int hR hS
  have hi : Integrable L ((law R hR : Measure ℝ).prod (law S hS : Measure ℝ)) :=
    (h₁.add h₂).sub (h₃.const_mul 2)
  have hc : Integrable (cut N) ((law R hR : Measure ℝ).prod (law S hS : Measure ℝ)) :=
    (integrable_prod_iff (cut_cont N).aestronglyMeasurable).mpr
      ⟨Eventually.of_forall fun _ => law_integrable hS _,law_integrable hR _⟩
  have h := integral_mono hc hi (cut_le N)
  unfold L at h
  rw [integral_sub (by exact h₁.add h₂) (h₃.const_mul 2),integral_const_mul,
    integral_add h₁ h₂,integral_fun_fst a,integral_fun_snd a,probReal_univ,one_smul,
    probReal_univ,one_smul,pair_integral hR hS] at h
  linarith

#print axioms pair_nn
#print axioms pair_resultant
#print axioms pair_discr
#print axioms pair_integral
#print axioms pair_cut
end TraceRepulsion
