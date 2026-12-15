import LocalLiftFactor
import LocalMixed
import LocalLinear

/-!
The prescribed lift has an archimedean conjugate outside the interval.
A low test with positive total defect bounds the total defect of every
distinct orbit in the logarithmic degree window.
-/

noncomputable section
open Real Polynomial TraceRoots TraceNormalize ChebUnit SweepLimit SweepExceptional
open SweepBase (defect)
open SweepTests (total)
open RadialRefund (rebate)
open scoped Classical
namespace LocalLiftMixed

variable {F : ℂ → ℂ} {C K : ℝ} {R p : P}

/-- The second leading coefficient detects the sign of the sum of the real parts. -/
theorem positive_of_next (hl : 0 < p.leadingCoeff) (hn : 0 < p.nextCoeff) :
    0 < total p := by
  apply (LocalMixed.total_pos_iff p).mpr
  intro hu
  have hs : 0 ≤ (p.aroots ℂ).sum.re := by
    change 0 ≤ Complex.reCLM (p.aroots ℂ).sum
    rw [map_multiset_sum]
    refine Multiset.sum_nonneg fun _ h => ?_
    obtain ⟨z,hz,rfl⟩ := Multiset.mem_map.mp h
    exact (hu z hz).2.1
  have hi := FaithfulSMul.algebraMap_injective ℤ ℂ
  have he := (IsAlgClosed.splits (p.map (algebraMap ℤ ℂ))).nextCoeff_eq_neg_sum_roots_mul_leadingCoeff
  rw [nextCoeff_map hi,leadingCoeff_map_of_injective hi] at he
  have hr := congrArg Complex.re he
  change (p.nextCoeff:ℂ).re = (-(p.leadingCoeff:ℂ) * (p.aroots ℂ).sum).re at hr
  simp at hr
  have hp : (0:ℝ) < p.leadingCoeff := by exact_mod_cast hl
  have hn' : (0:ℝ) < p.nextCoeff := by exact_mod_cast hn
  nlinarith

theorem positive {M l n : ℕ} (hM : 0 < M) (hl : l.Prime) (hnd : ¬ l ∣ M)
    (hn : 2 ≤ n) : 0 < total (LocalLift.poly M l n) := by
  have hp := LocalLift.factor hM hl hnd hn
  apply positive_of_next hp.lead
  rw [nextCoeff_of_natDegree_pos hp.degree,LocalLift.degree hM hn,Nat.add_sub_cancel,
    LocalLift.coeff,if_neg (by omega),if_pos rfl,if_neg (by omega),if_neg (by omega),
    zero_add,sub_zero,sub_zero]
  exact_mod_cast hl.pos

lemma explicit (hF : Differentiable ℂ F) (hs : RadialControl.Strong F C)
    (hk : ChebExceptional.Ready F K) (hR : Factor R) (hp : Low F p) (hne : R ≠ p) :
    weight F K p * (log |((resultant R p R.natDegree p.natDegree : ℤ) : ℝ)| +
      (∑ z ∈ rootsOf R, defect z) * total p / 8) ≤
      (R.natDegree:ℝ) * (score F R - value F) + 2*log ((R.natDegree:ℝ)+2) + 2 + 2*C := by
  have h := LocalLinear.finite hF hs hk hR {p} (by simpa using hp) (by simpa using hne)
  have hw := (SweepExceptional.positive hF hk hp).2
  have hd := ChebOrbit.pos hR
  have hn := log_nonneg (show (1:ℝ) ≤ (R.natDegree:ℝ)+2 by linarith)
  rw [Finset.sum_singleton,Finset.sum_singleton,SweepHeight.loss,mul_div_cancel₀ _ hd.ne'] at h
  have hx : (1 - weight F K p * p.natDegree) *
      max 0 (2*log ((R.natDegree:ℝ)+2) - R.natDegree * rebate R) ≤
      2*log ((R.natDegree:ℝ)+2) := by
    apply (mul_le_of_le_one_left (le_max_left _ _)
      (sub_le_self _ (mul_nonneg hw.le (Nat.cast_nonneg _)))).trans
    exact max_le (mul_nonneg (by norm_num) hn)
      (sub_le_self _ (mul_nonneg hd.le (RadialRefund.rebate_nonneg hR)))
  linarith

theorem window (hF : Differentiable ℂ F) (hp : Low F p) (ht : 0 < total p) :
    ∃ B : ℝ, 0 < B ∧ ∀ R : P, Factor R → R ≠ p →
      score F R ≤ value F + log ((R.natDegree:ℝ)+2) / R.natDegree →
      ∑ z ∈ rootsOf R, defect z ≤ B * log ((R.natDegree:ℝ)+2) := by
  obtain ⟨C,hs⟩ := RadialControl.strong hF
  obtain ⟨K,hk⟩ := ChebExceptional.ready hF
  have hw := (SweepExceptional.positive hF hk hp).2
  have hc := hs.1
  have h₂ := log_pos (show (1:ℝ) < 2 by norm_num)
  have hw' : 0 < weight F K p * total p / 8 := by positivity
  refine ⟨(weight F K p * total p / 8)⁻¹ * (3+(2+2*C)/log 2),by positivity,?_⟩
  intro R hR hne hh
  rw [mul_assoc,le_inv_mul_iff₀ hw']
  have he := explicit hF hs hk hR hp hne
  have hl : log 2 ≤ log ((R.natDegree:ℝ)+2) :=
    log_le_log (by norm_num) (by linarith [ChebOrbit.pos hR])
  have hv := mul_le_mul_of_nonneg_left hl
    (show 0 ≤ (2+2*C) / log 2 by positivity)
  rw [div_mul_cancel₀ _ h₂.ne'] at hv
  have hm := (le_div_iff₀ (ChebOrbit.pos hR)).mp (sub_le_iff_le_add'.mpr hh)
  have hr : 0 ≤ log |((resultant R p R.natDegree p.natDegree : ℤ) : ℝ)| :=
    log_nonneg (by exact_mod_cast Int.one_le_abs (ChebPair.resultant_log hR hp.factor hne).1)
  linarith [mul_nonneg hw.le hr]

#print axioms positive_of_next
#print axioms positive
#print axioms explicit
#print axioms window
end LocalLiftMixed

