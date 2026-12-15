import ChebWeightedDual
import ChebValue

/-!
Exact attainment of the continuous weighted minimum. A single pair
consisting of a probability and a logarithmic allowance attains the
threshold defined by all nonzero integer polynomials. -/
noncomputable section
open MeasureTheory Real Filter Polynomial ChebWeighted
open scoped Classical
namespace ChebMain
variable {K : Set ℝ} {F : ℝ → ℝ} {B t : ℝ}

def levels (K : Set ℝ) (F : ℝ → ℝ) :=
  {s : ℝ | Lower K (fun x => s - F x)}

lemma level_iff (K : Set ℝ) (F : ℝ → ℝ) (s : ℝ) :
    s ∈ levels K F ↔ ∀ p : ChebWeighted.P, p ≠ 0 →
      ∃ x ∈ K, exp (-s * p.natDegree) ≤ normAt p (fun y => -F y) x := by
  unfold levels Lower
  simp only [Set.mem_ofPred_eq]
  refine forall_congr' fun p => forall_congr' fun _ => exists_congr fun x =>
    and_congr_right fun _ => ?_
  have hh : normAt p (fun y => s - F y) x =
      exp (s * p.natDegree) * normAt p (fun y => -F y) x := by
    unfold normAt
    rw [← mul_assoc,← exp_add]
    congr 2
    ring
  rw [hh,neg_mul,exp_neg,inv_eq_one_div,div_le_iff₀ (exp_pos _),mul_comm]

lemma closed (hk : IsCompact K) (hne : K.Nonempty) (hf : Continuous F) :
    IsClosed (levels K F) := by
  have he : levels K F = ⋂ (p : ChebWeighted.P) (_ : p ≠ 0),
      {s : ℝ | ∃ x ∈ K, exp (-s * p.natDegree) ≤ normAt p (fun y => -F y) x} := by
    ext s
    simp only [level_iff,Set.mem_iInter,Set.mem_ofPred_eq]
  rw [he]
  refine isClosed_iInter fun p => isClosed_iInter fun _ => ?_
  obtain ⟨y,hy,hmax⟩ := hk.exists_isMaxOn hne (cont p hf.neg).continuousOn
  have e : {s : ℝ | ∃ x ∈ K, exp (-s * p.natDegree) ≤ normAt p (fun y => -F y) x} =
      {s : ℝ | exp (-s * p.natDegree) ≤ normAt p (fun z => -F z) y} := by
    ext s
    constructor
    · rintro ⟨x,hx,h⟩
      exact h.trans (hmax hx)
    exact fun h => ⟨y,hy,h⟩
  rw [e]
  exact isClosed_le (by fun_prop) continuous_const

lemma avg_sub (hk : IsCompact K) (hf : Continuous F) (μ : ProbabilityMeasure K) (s : ℝ) :
    avg μ (fun x => s - F x) = s - avg μ F := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hk
  have hi : Integrable (fun x : K => F x) (μ : Measure K) :=
    (hf.comp continuous_subtype_val).integrable_of_hasCompactSupport (.of_compactSpace _)
  unfold avg
  rw [integral_sub (integrable_const s) hi,integral_const,probReal_univ,one_smul]

lemma weighted_iff (hk : IsCompact K) (hf : Continuous F) (s : ℝ) :
    s ∈ levels K F ↔ ∃ (μ : ProbabilityMeasure K) (H : ℝ),
      ChebDual.Tests μ H ∧ H + avg μ F = s := by
  rw [show s ∈ levels K F ↔ Lower K (fun x => s-F x) from Iff.rfl,
    ChebWeighted.alternative (W:=fun x => s - F x) hk (continuous_const.sub hf)]
  simp_rw [avg_sub hk hf]
  constructor
  · rintro ⟨μ,hm⟩
    exact ⟨μ,_,hm,sub_add_cancel _ _⟩
  rintro ⟨μ,H,hm,rfl⟩
  exact ⟨μ,by rwa [add_sub_cancel_right]⟩

theorem minimum (hk : IsCompact K) (hf : Continuous F) (hb : ChebProduct.Lower K B) :
    ∃ (μ : ProbabilityMeasure K) (H : ℝ), ChebDual.Tests μ H ∧
      IsLeast (levels K F) (H + avg μ F) ∧
      ∀ (ν : ProbabilityMeasure K) (A : ℝ), ChebDual.Tests ν A →
        H + avg μ F ≤ A + avg ν F := by
  obtain ⟨ν,hν⟩ := ChebDual.certificate hk hb
  have hn : (levels K F).Nonempty :=
    ⟨_,(weighted_iff hk hf _).mpr ⟨ν,B,hν,rfl⟩⟩
  obtain ⟨y,_,hy⟩ := hk.exists_isMaxOn hb.nonempty (cont X hf.neg).continuousOn
  have hh : BddBelow (levels K F) := by
    refine ⟨-log (normAt X (fun x => -F x) y),fun s hs => ?_⟩
    obtain ⟨x,hx,he⟩ := (level_iff K F s).mp hs X X_ne_zero
    rw [natDegree_X,Nat.cast_one,mul_one] at he
    have hl := log_le_log (exp_pos _) (he.trans (hy hx))
    rw [log_exp] at hl
    exact neg_le.mp hl
  have hmin : IsLeast (levels K F) (sInf (levels K F)) :=
    ⟨(closed hk hb.nonempty hf).csInf_mem hn hh,fun _ hs => csInf_le hh hs⟩
  obtain ⟨μ,H,hm,hv⟩ := (weighted_iff hk hf _).mp hmin.1
  refine ⟨μ,H,hm,hv.symm ▸ hmin,fun σ A ha => ?_⟩
  exact hv.le.trans (hmin.2 ((weighted_iff hk hf _).mpr ⟨σ,A,ha,rfl⟩))

theorem unit_minimum (hf : Continuous F) :
    ∃ (μ : ProbabilityMeasure (Set.Icc (0:ℝ) 1)) (H : ℝ), log 2 < H ∧
      ChebDual.Tests μ H ∧ IsLeast (levels (Set.Icc 0 1) F) (H + avg μ F) ∧
      -2 * H ≤ TraceEmbedding.energy ((μ : Measure (Set.Icc (0:ℝ) 1)).map Subtype.val) := by
  obtain ⟨μ,H,hm,hmin,_⟩ := minimum isCompact_Icc hf
    (ChebValue.feasible (show (0:ℝ) < 1 from zero_lt_one))
  have hp := ChebValue.unit_strict.trans_le
    ((ChebValue.interval_min zero_lt_one).2 (ChebDual.lower isCompact_Icc hm))
  exact ⟨μ,H,hp,hm,hmin,(ChebEnergy.log_energy_bound
    ((log_nonneg (by norm_num : (1:ℝ) ≤ 2)).trans hp.le) (ChebCertificate.push hm)).2.2⟩

#print axioms weighted_iff
#print axioms minimum
#print axioms unit_minimum
end ChebMain
