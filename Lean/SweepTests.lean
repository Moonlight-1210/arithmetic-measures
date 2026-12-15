import SweepDisk
import SweepMix
import SweepHeight
import ChebLimit

/-! The swept finite row passes every nondivisor test, with a surplus
measuring how much of the test polynomial lies off the interval.
Multiplicity in the test polynomial is retained. -/
noncomputable section
open MeasureTheory Real Filter TraceRoots TraceNormalize Polynomial ChebUnit
open SweepBase SweepHeight SweepDisk ChebOrbit ChebStability
open scoped Classical Topology
namespace SweepTests

def total (p : P) := ((p.aroots ℂ).map defect).sum

lemma total_nonneg (p : P) : 0 ≤ total p :=
  Multiset.sum_nonneg (fun _ h => by
    obtain ⟨w,_,rfl⟩ := Multiset.mem_map.mp h
    exact defect_nonneg w)

lemma factors (z : ℂ) (s : Multiset ℂ) (hn : z ∉ s) :
    (∀ᵐ x : ℝ ∂β z, (x:ℂ) ∉ s) ∧
    Integrable (fun x : ℝ => rootLog s (x:ℂ)) (β z) ∧
    rootLog s z - s.card * G z + defect z * (s.map defect).sum / 8 ≤
      ∫ x : ℝ, rootLog s (x:ℂ) ∂β z := by
  induction s using Multiset.induction_on with
  | empty => simp [rootLog]
  | cons a s ih =>
    simp only [Multiset.mem_cons,not_or] at hn
    obtain ⟨ha,hi,_⟩ := potential hn.1
    obtain ⟨hb,hj,hl⟩ := ih hn.2
    have he (w : ℂ) : rootLog (a ::ₘ s) w = log ‖w-a‖ + rootLog s w := by simp [rootLog]
    simp_rw [he]
    refine ⟨?_,hi.add hj,?_⟩
    · filter_upwards [ha,hb] with x hx hy
      simpa only [Multiset.mem_cons,not_or] using And.intro hx hy
    rw [integral_add hi hj,Multiset.card_cons,Nat.cast_add,Nat.cast_one,
      Multiset.map_cons,Multiset.sum_cons]
    linarith [strengthened hn.1]

variable {R p : P} {z : ℂ}

theorem point (hp : p ≠ 0) (hn : aeval z p ≠ 0) :
    (∀ᵐ x : ℝ ∂β z, aeval (x:ℂ) p ≠ 0) ∧
    Integrable (fun x : ℝ => log ‖aeval (x:ℂ) p‖) (β z) ∧
    log ‖aeval z p‖ - p.natDegree * G z + defect z * total p / 8 ≤
      ∫ x : ℝ, log ‖aeval (x:ℂ) p‖ ∂β z := by
  have h : z ∉ p.aroots ℂ := fun he => hn (mem_aroots.mp he).2
  obtain ⟨ha,hi,hl⟩ := factors z _ h
  have he : (fun x : ℝ => log ‖aeval (x:ℂ) p‖) =ᵐ[β z]
      (fun x => logLead p + rootLog (p.aroots ℂ) x) := by
    filter_upwards [ha] with x hx
    rw [fact_eval]
    exact (lead_log_multiset p hp x _ hx).2
  refine ⟨ha.mono fun x hx h₀ => hx (mem_aroots.mpr ⟨hp,h₀⟩),
    ((integrable_const _).add hi).congr he.symm,?_⟩
  rw [integral_congr_ae he,integral_add (integrable_const _) hi,integral_const,
    probReal_univ,one_smul,fact_eval,(lead_log_multiset p hp z _ h).2]
  rw [TraceExceptions.roots_card] at hl
  unfold rootLog total at *
  linarith

def law (R : P) (hR : Factor R) : ProbabilityMeasure ℝ :=
  ⟨SweepMix.mix R β,SweepMix.probability hR probability⟩

lemma supp (hR : Factor R) : (law R hR : Measure ℝ).support ⊆ I :=
  SweepMix.support hR support

theorem test (hR : Factor R) (hp : p ≠ 0) (hnd : ¬R ∣ p) :
    (∀ᵐ x : ℝ ∂(law R hR : Measure ℝ), aeval (x:ℂ) p ≠ 0) ∧
    Integrable (fun x : ℝ => log ‖aeval (x:ℂ) p‖) (law R hR : Measure ℝ) ∧
    -SweepHeight.H R * p.natDegree + loss R * total p / 8 ≤
      ∫ x : ℝ, log ‖aeval (x:ℂ) p‖ ∂(law R hR : Measure ℝ) := by
  have hn (x : ℂ) (hx : x ∈ rootsOf R) : aeval x p ≠ 0 := fun he =>
    hnd (hR.divides (z:=x) (mem_aroots.mp (by simpa [rootsOf] using hx :
      x ∈ R.aroots ℂ)).2 he)
  have hi := fun x hx => (point hp (hn x hx)).2.1
  refine ⟨SweepMix.ae hR fun x hx => (point hp (hn x hx)).1,SweepMix.integrable hR hi,?_⟩
  have ht := Finset.sum_le_sum fun x hx => (point hp (hn x hx)).2.2
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.sum_div,
    ← Finset.sum_mul] at ht
  rw [law,ProbabilityMeasure.coe_mk,SweepMix.integral hR hi,SweepHeight.H,loss]
  have hd := pos hR
  have hr := resultant_bound R p p.natDegree le_rfl hR.irred.ne_zero hR.simple hn
  field_simp
  linarith

theorem rows {r : ℕ → P} (hr : ∀ n, Factor (r n)) (hinj : Function.Injective r) :
    ChebPass.Rows (fun n => law (r n) (hr n)) (fun n => SweepHeight.H (r n)) where
  supp n := supp (hr n)
  tests p hp := by
    filter_upwards [ChebEmpirical.eventually_not_dvd hr hinj hp] with n hn
    obtain ⟨ha,hi,hl⟩ := test (hr n) hp hn
    exact ⟨ha,hi,(le_add_of_nonneg_right (div_nonneg
      (mul_nonneg (loss_nonneg _) (total_nonneg _)) (by norm_num))).trans hl⟩

#print axioms point
#print axioms test
#print axioms rows
end SweepTests
