import LocalResultant
import LocalProfile
import RadialAnchors

/-! A small weighted orbit with sufficiently large discriminant
contribution avoids every reduction of a fixed exceptional polynomial,
at every finite place simultaneously. -/
noncomputable section
open Real TraceNormalize TraceRoots Polynomial ChebUnit SweepLimit SweepHeight
open LocalChord LocalProfile RadialRefund
open scoped Classical
namespace LocalUnits

variable {R p : P} {F : ℂ → ℂ}

theorem norm (K : Type*) [NormedField K] [CharZero K] [IsUltrametricDist K] [IsAlgClosed K]
    (hR : Factor R) (hp : Factor p) (hne : R ≠ p)
    (hu : |resultant R p R.natDegree p.natDegree| = 1)
    {z : K} (hz : z ∈ (R.aroots K).toFinset) :
    ‖aeval z p‖ = (m z)^p.natDegree := by
  let f := p.map (algebraMap ℤ K)
  have hc := LocalResultant.unit K hR hp hne hu z hz
  have hs : f.supNorm = 1 :=
    LocalGauss.primitive_norm K (hp.irred.isPrimitive hp.degree.ne')
  have hf : (f.roots.map (fun a => chord z (some a))).prod = 1 := by
    have he : f.roots.map (fun a => chord z (some a)) = f.roots.map (fun _ => (1:ℝ)) :=
      Multiset.map_congr rfl fun a ha => hc a (Multiset.mem_toFinset.mpr ha)
    rw [he]
    simp
  have he : profile z f = 1 := by rw [← at_chord,extend,hs,hf,mul_one]
  rw [profile,div_eq_iff (pow_ne_zero _ (pos z).ne'),one_mul] at he
  unfold f at he
  rw [eval_map_algebraMap,natDegree_map_eq_of_injective
    (FaithfulSMul.algebraMap_injective ℤ K)] at he
  exact he

theorem threshold (hF : Differentiable ℂ F) (hp : SweepExceptional.Low F p) :
    ∃ B : ℝ, 0 < B ∧ ∀ R : P, Factor R → R ≠ p → score F R ≤ value F →
      (R.natDegree:ℝ) * exp (-(R.natDegree:ℝ)*rebate R/2) < B →
      |resultant R p R.natDegree p.natDegree| = 1 := by
  obtain ⟨C,hc⟩ := RadialControl.strong hF
  obtain ⟨K,hk⟩ := ChebExceptional.ready hF
  have hw := (SweepExceptional.positive hF hk hp).2
  have hl := log_pos (show (1:ℝ) < 2 by norm_num)
  have hn := hc.1
  refine ⟨SweepExceptional.weight F K p * log 2 / (6+2*C),by positivity,?_⟩
  intro R hR hne hlow hh
  apply RadialUnit.unit hF hc hk hR hp hne hlow
  rw [lt_div_iff₀ (by positivity : 0 < 6+2*C)] at hh
  linarith

theorem all_places (hF : Differentiable ℂ F) (hp : SweepExceptional.Low F p) :
    ∃ B : ℝ, 0 < B ∧ ∀ R : P, Factor R → R ≠ p → score F R ≤ value F →
      (R.natDegree:ℝ) * exp (-(R.natDegree:ℝ)*rebate R/2) < B →
      ∀ (K : Type) [NormedField K] [CharZero K] [IsUltrametricDist K] [IsAlgClosed K],
      ∀ z ∈ (R.aroots K).toFinset, ‖aeval z p‖ = (m z)^p.natDegree := by
  obtain ⟨B,hB,h⟩ := threshold hF hp
  refine ⟨B,hB,?_⟩
  intro R hR hne hlow hh K _ _ _ _ z hz
  exact norm K hR hp.factor hne (h R hR hne hlow hh) hz

#print axioms LocalUnits.norm
#print axioms threshold
#print axioms all_places
end LocalUnits
