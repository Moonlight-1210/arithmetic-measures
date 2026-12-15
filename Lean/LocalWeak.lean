import LocalChord
import LocalDiscr

/-!
Weak convergence of ultrametric chordal profiles. The test functions
live on the full product, with no countability condition on the set of
centres. Probability measures below use its Borel sigma algebra.
-/
noncomputable section
open Real MeasureTheory Filter LocalChord
open scoped Classical Topology ENNReal
namespace LocalWeak

variable {K : Type*} [NormedField K] [IsUltrametricDist K]

lemma control (f : BoundedContinuousFunction (Option K → ℝ) ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (T : Finset (Option K)) (C : Option K → ℝ), (∀ a, 0 ≤ C a) ∧
      ∀ z : K, |f (chord z) - f (fun _ => 1)| ≤ ε + ∑ a ∈ T, C a * weight z a := by
  let e : Option K → ℝ := fun _ => 1
  have ht : f ⁻¹' Metric.ball (f e) ε ∈ 𝓝 e :=
    (f.continuous.tendsto e) (Metric.ball_mem_nhds _ hε)
  rw [nhds_pi,Filter.mem_pi'] at ht
  obtain ⟨T,t,hm,hu⟩ := ht
  choose δ hδ hd using fun a => Metric.mem_nhds_iff.mp (hm a)
  let C := fun a => 2*‖f‖/δ a
  have hc (a) : 0 ≤ C a := div_nonneg (by positivity) (hδ a).le
  refine ⟨T,C,hc,?_⟩
  intro z
  have hn (a) (_ : a ∈ T) := mul_nonneg (hc a) (weight_nn z a)
  by_cases hz : chord z ∈ Set.pi (↑T) t
  · have hh : dist (f (chord z)) (f e) < ε := Metric.mem_ball.mp (hu hz)
    rw [Real.dist_eq] at hh
    exact hh.le.trans (le_add_of_nonneg_right (Finset.sum_nonneg hn))
  have ha : ∃ a ∈ T, chord z a ∉ t a := by
    by_contra! h
    exact hz (fun a ha => h a ha)
  obtain ⟨a,ha,hh⟩ := ha
  have hl : δ a ≤ weight z a := by
    apply le_of_not_gt
    intro h
    apply hh
    apply hd a
    rw [Metric.mem_ball,Real.dist_eq,abs_sub_comm,abs_of_nonneg]
    · exact h
    exact weight_nn z a
  have hnorm : |f (chord z) - f e| ≤ 2*‖f‖ := by
    rw [← Real.norm_eq_abs,two_mul]
    exact (norm_sub_le _ _).trans (add_le_add (f.norm_coe_le_norm _) (f.norm_coe_le_norm _))
  have he : C a * δ a = 2*‖f‖ := div_mul_cancel₀ _ (hδ a).ne'
  rw [← he] at hnorm
  exact hnorm.trans ((mul_le_mul_of_nonneg_left hl (hc a)).trans
    ((Finset.single_le_sum hn ha).trans (le_add_of_nonneg_left hε.le)))

variable {S : ℕ → Finset K}

theorem test (hs : ∀ n, (S n).Nonempty)
    (hw : ∀ a : Option K, Tendsto (fun n => (∑ z ∈ S n, weight z a)/(S n).card)
      atTop (𝓝 0))
    (f : BoundedContinuousFunction (Option K → ℝ) ℝ) :
    Tendsto (fun n => (∑ z ∈ S n, f (chord z))/(S n).card) atTop
      (𝓝 (f (fun _ => 1))) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨T,C,_,hc⟩ := control f (half_pos hε)
  have ht : Tendsto (fun n => ∑ a ∈ T, C a * ((∑ z ∈ S n, weight z a)/(S n).card))
      atTop (𝓝 0) := by
    simpa only [mul_zero,Finset.sum_const_zero] using
      tendsto_finsetSum (f:=fun a n => C a * ((∑ z ∈ S n, weight z a)/(S n).card)) T
        (fun a _ => (hw a).const_mul (C a))
  filter_upwards [ht.eventually (gt_mem_nhds (half_pos hε))] with n hn
  have hd : 0 < ((S n).card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr (hs n))
  have hh := Finset.sum_le_sum (s:=S n) fun z _ => hc z
  have hsum := (Finset.abs_sum_le_sum_abs _ _).trans hh
  rw [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,
    Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,Finset.sum_comm] at hsum
  simp only [← Finset.mul_sum] at hsum
  have hl := div_le_div_of_nonneg_right hsum hd.le
  rw [← abs_of_pos hd,← abs_div,abs_of_pos hd,sub_div,mul_div_cancel_left₀ _ hd.ne',
    add_div,mul_div_cancel_left₀ _ hd.ne'] at hl
  simp only [← mul_div_assoc] at hn
  rw [← Finset.sum_div] at hn
  rw [Real.dist_eq]
  exact hl.trans_lt (by linarith)

/-- The type synonym separates the Borel sigma algebra of the product
from the cylinder sigma algebra when K is uncountable. -/
def Profiles (K : Type*) := Option K → ℝ

instance {K : Type*} : TopologicalSpace (Profiles K) :=
  inferInstanceAs (TopologicalSpace (Option K → ℝ))

instance {K : Type*} : T1Space (Profiles K) :=
  inferInstanceAs (T1Space (Option K → ℝ))

instance {K : Type*} : MeasurableSpace (Profiles K) := borel _

instance {K : Type*} : BorelSpace (Profiles K) := ⟨rfl⟩

def gauss (K : Type*) : ProbabilityMeasure (Profiles K) :=
  ⟨Measure.dirac (show Profiles K from fun _ => 1),inferInstance⟩

def profile (z : K) : Profiles K := chord z

def law (s : Finset K) (hs : s.Nonempty) : ProbabilityMeasure (Profiles K) :=
  ⟨(s.card : ℝ≥0∞)⁻¹ • ∑ z ∈ s, Measure.dirac (profile z), by
    constructor
    rw [Measure.smul_apply,smul_eq_mul]
    simp only [Measure.finsetSum_apply,measure_univ,Finset.sum_const,nsmul_eq_mul,mul_one]
    exact ENNReal.inv_mul_cancel (by exact_mod_cast (Finset.card_pos.mpr hs).ne')
      (by finiteness)⟩

omit [IsUltrametricDist K] in
theorem law_integral {s : Finset K} (hs : s.Nonempty) (f : Profiles K → ℝ) :
    (∫ x, f x ∂(law s hs : Measure (Profiles K))) =
      (∑ z ∈ s, f (chord z))/s.card := by
  have hi (z : K) (_ : z ∈ s) : Integrable f (Measure.dirac (profile z)) :=
    integrable_dirac (by finiteness)
  rw [law,ProbabilityMeasure.coe_mk,integral_smul_measure,integral_finsetSum_measure hi,
    ENNReal.toReal_inv,ENNReal.toReal_natCast,smul_eq_mul,div_eq_inv_mul]
  exact congrArg ((s.card:ℝ)⁻¹ * ·) (Finset.sum_congr rfl fun z _ => integral_dirac f (profile z))

theorem weak (hs : ∀ n, (S n).Nonempty)
    (hw : ∀ a : Option K, Tendsto (fun n => (∑ z ∈ S n, weight z a)/(S n).card)
      atTop (𝓝 0)) :
    Tendsto (fun n => law (S n) (hs n)) atTop (𝓝 (gauss K)) := by
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro f
  rw [gauss,ProbabilityMeasure.coe_mk,integral_dirac]
  exact (test hs hw f).congr' (Eventually.of_forall fun n => (law_integral (hs n) f).symm)

#print axioms control
#print axioms test
#print axioms law_integral
#print axioms weak
end LocalWeak
