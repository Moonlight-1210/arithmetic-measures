import ChebBernstein
import TraceArcsineFour

/-!
The unit circle measure transported by a disk automorphism. All formulas
also hold for a parameter on the boundary, in which case the transport
is constant off a singleton. The logarithm identities are used only
where both numerator and denominator are nonzero.
-/
noncomputable section
open MeasureTheory Filter Real TraceCircleMeasure ChebBernstein
open scoped Classical ComplexConjugate
namespace SweepMobius

variable {u v : ℂ}

def φ (u ζ : ℂ) := (u + ζ) / (conj u * ζ + 1)

lemma affine_ne (a b : ℂ) (hb : b ≠ 0) : ∀ᵐ ζ ∂ω 0 1, a*ζ + b ≠ 0 := by
  by_cases ha : a = 0
  · exact Eventually.of_forall fun ζ => by simpa [ha] using hb
  have hh : ∀ᶠ ζ in TraceMajorant.Avg.onCircle, ζ ≠ -b/a :=
    compl_singleton_mem_codiscreteWithin (-b/a)
  filter_upwards [hh.filter_mono TraceArcsineFour.transfer] with ζ hζ
  intro h
  apply (show ζ ≠ -b/a from hζ)
  rw [eq_div_iff ha, mul_comm]
  exact add_eq_zero_iff_eq_neg.mp h

lemma affine_integrable (a b : ℂ) :
    Integrable (fun ζ => log ‖a*ζ + b‖) (ω 0 1) :=
  int_circle (by fun_prop) (MeromorphicOn.circleIntegrable_log_norm
    (f := fun ζ => a*ζ + b) (fun _ _ => by fun_prop))

lemma affine_mean (a b : ℂ) :
    (∫ ζ, log ‖a*ζ + b‖ ∂ω 0 1) = log (max ‖a‖ ‖b‖) :=
  (avg_circle _ _ (by fun_prop)).trans (TracePoisson.affine_mean a b)

lemma ae_unit (u : ℂ) : ∀ᵐ ζ ∂ω 0 1, ‖φ u ζ‖ = 1 := by
  filter_upwards [TraceArcsineFour.on_sphere, affine_ne (conj u) 1 one_ne_zero]
    with ζ hζ hd
  have hζ' : ‖ζ‖ = 1 := by simpa [mem_sphere_iff_norm] using hζ
  have he : conj (u+ζ) * ζ = conj u * ζ + 1 := by
    rw [map_add, add_mul, Complex.conj_mul', hζ']
    simp
  have hh := congrArg norm he
  rw [norm_mul, Complex.norm_conj, hζ', mul_one] at hh
  rw [φ, norm_div, hh, div_self (norm_ne_zero_iff.mpr hd)]

lemma ae_boundary (hu : ‖u‖ = 1) : ∀ᵐ ζ ∂ω 0 1, φ u ζ = u := by
  filter_upwards [affine_ne (conj u) 1 one_ne_zero] with ζ hd
  rw [φ, div_eq_iff hd, mul_add, ← mul_assoc, Complex.mul_conj', hu]
  simp [add_comm]

lemma quotient_mean (hu : ‖u‖ ≤ 1) (a b : ℂ) (hb : b ≠ 0) (g : ℂ → ℂ)
    (hg : ∀ ζ, conj u * ζ + 1 ≠ 0 → g ζ = (a*ζ + b) / (conj u * ζ + 1)) :
    (∀ᵐ ζ ∂ω 0 1, g ζ ≠ 0) ∧ Integrable (fun ζ => log ‖g ζ‖) (ω 0 1) ∧
      (∫ ζ, log ‖g ζ‖ ∂ω 0 1) = log (max ‖a‖ ‖b‖) := by
  have he : ∀ᵐ ζ ∂ω 0 1, g ζ ≠ 0 ∧
      log ‖g ζ‖ = log ‖a*ζ + b‖ - log ‖conj u * ζ + 1‖ := by
    filter_upwards [affine_ne a b hb, affine_ne (conj u) 1 one_ne_zero] with ζ hn hd
    rw [hg ζ hd]
    exact ⟨div_ne_zero hn hd, by rw [norm_div,
      log_div (norm_ne_zero_iff.mpr hn) (norm_ne_zero_iff.mpr hd)]⟩
  have hi := affine_integrable a b
  have hj := affine_integrable (conj u) 1
  have heq : (fun ζ => log ‖g ζ‖) =ᵐ[ω 0 1]
      (fun ζ => log ‖a*ζ + b‖ - log ‖conj u * ζ + 1‖) := he.mono fun _ h => h.2
  refine ⟨he.mono fun _ h => h.1, (hi.sub hj).congr heq.symm, ?_⟩
  rw [integral_congr_ae heq, integral_sub hi hj, affine_mean, affine_mean,
    Complex.norm_conj, norm_one, max_eq_right hu, log_one, sub_zero]

lemma disk_dist (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) :
    ‖u - v‖ ≤ ‖1 - conj u * v‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  have h := mul_nonneg
    (sub_nonneg.mpr (pow_le_one₀ (norm_nonneg u) hu (n:=2)))
    (sub_nonneg.mpr (pow_le_one₀ (norm_nonneg v) hv (n:=2)))
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_sub,
    Complex.normSq_sub, Complex.normSq_one, one_mul, map_mul (starRingEnd ℂ), starRingEnd_self_apply,
    Complex.normSq_mul, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq,
    Complex.normSq_eq_norm_sq, Complex.norm_conj]
  linarith

theorem first (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) (hne : u ≠ v) :
    (∀ᵐ ζ ∂ω 0 1, φ u ζ - v ≠ 0) ∧ Integrable (fun ζ => log ‖φ u ζ - v‖) (ω 0 1) ∧
      (∫ ζ, log ‖φ u ζ - v‖ ∂ω 0 1) = log ‖1 - conj u * v‖ := by
  have h := quotient_mean hu (1 - conj u * v) (u - v) (sub_ne_zero.mpr hne)
    (fun ζ => φ u ζ - v) (by
      intro ζ hd
      rw [φ, eq_div_iff hd, sub_mul, div_mul_cancel₀ _ hd]
      ring)
  rwa [max_eq_left (disk_dist hu hv)] at h

theorem second (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) (hne : 1 - u*v ≠ 0) :
    (∀ᵐ ζ ∂ω 0 1, 1 - φ u ζ*v ≠ 0) ∧ Integrable (fun ζ => log ‖1 - φ u ζ*v‖) (ω 0 1) ∧
      (∫ ζ, log ‖1 - φ u ζ*v‖ ∂ω 0 1) = log ‖1 - u*v‖ := by
  have h := quotient_mean hu (conj u - v) (1 - u*v) hne
    (fun ζ => 1 - φ u ζ*v) (by
      intro ζ hd
      rw [φ, eq_div_iff hd, sub_mul, mul_right_comm _ v, div_mul_cancel₀ _ hd]
      ring)
  have hd := disk_dist (u:=conj u) (by rwa [Complex.norm_conj]) hv
  rw [starRingEnd_self_apply] at hd
  rwa [max_eq_right hd] at h

#print axioms SweepMobius.first
#print axioms SweepMobius.second
end SweepMobius

