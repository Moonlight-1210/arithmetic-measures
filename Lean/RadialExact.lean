import RadialBase

/-!
Exact radial potential, including coincident disk coordinates.
The first linear factor can be reflected across the unit circle,
leaving only two factors whose constant terms are nonzero.
-/
noncomputable section
open MeasureTheory Filter Real TraceCircleMeasure SweepBase SweepMobius ChebBernstein
open scoped Classical ComplexConjugate
namespace RadialBase

variable {r : ℝ} {a v : ℂ}

lemma radial_lt (hr : 0 < r) (hr1 : r < 1) (z : ℂ) : ‖(r:ℂ)*u z‖ < 1 := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
  exact (mul_le_of_le_one_right hr.le (u_le z)).trans_lt hr1

lemma radial_ne (hr : 0 < r) (z : ℂ) : (r:ℂ)*u z ≠ 0 :=
  mul_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne') (u_ne z)

lemma one_sub_ne (ha : ‖a‖ < 1) (hv : ‖v‖ ≤ 1) : 1 - a*v ≠ 0 := by
  have hl : ‖a*v‖ < 1 := by
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) hv).trans_lt ha
  intro h
  rw [← sub_eq_zero.mp h, norm_one] at hl
  exact lt_irrefl _ hl

lemma reflect {p : ℂ} (hp : ‖p‖ = 1) (v : ℂ) :
    ‖p - v‖ = ‖1 - conj v * p‖ := by
  have he := SweepKernel.disk_identity v p
  rw [hp, norm_sub_rev v p] at he
  nlinarith [norm_nonneg (p-v), norm_nonneg (1 - conj v * p)]

lemma first_strict (ha : ‖a‖ < 1) (hv : ‖v‖ ≤ 1) :
    (∀ᵐ ζ ∂ω 0 1, φ a ζ - v ≠ 0) ∧ Integrable (fun ζ => log ‖φ a ζ - v‖) (ω 0 1) ∧
      (∫ ζ, log ‖φ a ζ - v‖ ∂ω 0 1) = log ‖1 - conj a * v‖ := by
  have hvc : ‖conj v‖ ≤ 1 := by rwa [Complex.norm_conj]
  obtain ⟨hn, hi, he⟩ := SweepMobius.second ha.le hvc (one_sub_ne ha hvc)
  have hh : ∀ᵐ ζ ∂ω 0 1, ‖φ a ζ - v‖ = ‖1 - φ a ζ * conj v‖ :=
    (ae_unit a).mono fun ζ hζ => by rw [reflect hζ, mul_comm (conj v)]
  have heq : (fun ζ => log ‖φ a ζ - v‖) =ᵐ[ω 0 1] fun ζ => log ‖1 - φ a ζ * conj v‖ :=
    hh.mono fun _ h => congrArg log h
  refine ⟨?_, hi.congr heq.symm, ?_⟩
  · filter_upwards [hh, hn] with ζ h hζ
    exact norm_ne_zero_iff.mp (h.symm ▸ norm_ne_zero_iff.mpr hζ)
  rw [integral_congr_ae heq, he, ← Complex.norm_conj (1 - a * conj v),
    map_sub, map_one, map_mul, starRingEnd_self_apply]

/-- No condition relating J(a) and J(v) is needed. In particular the
formula is valid with a = v when the two disk points coincide. -/
theorem disk_exact (ha : ‖a‖ < 1) (hv : v ≠ 0) (hv1 : ‖v‖ ≤ 1) :
    (∀ᵐ x : ℝ ∂SweepInterval.β a, (x:ℂ) ≠ J v) ∧
    Integrable (fun x : ℝ => log ‖(x:ℂ) - J v‖) (SweepInterval.β a) ∧
    (∫ x : ℝ, log ‖(x:ℂ) - J v‖ ∂SweepInterval.β a) =
      log ‖1 - conj a * v‖ + log ‖1 - a*v‖ - log (4*‖v‖) := by
  obtain ⟨hn,hi,hf⟩ := first_strict ha hv1
  obtain ⟨hb,hj,hg⟩ := SweepMobius.second ha.le hv1 (one_sub_ne ha hv1)
  have hh : ∀ᵐ ζ ∂ω 0 1, (SweepInterval.point a ζ:ℂ) ≠ J v ∧
      log ‖(SweepInterval.point a ζ:ℂ) - J v‖ =
        log ‖φ a ζ - v‖ + log ‖1 - φ a ζ*v‖ - log (4*‖v‖) := by
    filter_upwards [ae_unit a, SweepInterval.ae_point a, hn, hb] with ζ hζ hx hy hz
    rw [hx.2]
    exact SweepInterval.log_identity hζ hv hy hz
  have hm : Measurable (fun x : ℝ => log ‖(x:ℂ) - J v‖) := by fun_prop
  have hmap := (SweepInterval.point_measurable a).aemeasurable (μ:=ω 0 1)
  rw [SweepInterval.β, integrable_map_measure hm.aestronglyMeasurable hmap,
    integral_map hmap hm.aestronglyMeasurable]
  have he : (fun ζ => log ‖(SweepInterval.point a ζ:ℂ) - J v‖) =ᵐ[ω 0 1]
      (fun ζ => log ‖φ a ζ - v‖ + log ‖1 - φ a ζ*v‖ - log (4*‖v‖)) :=
    hh.mono fun _ h => h.2
  refine ⟨?_, ((hi.add hj).sub (integrable_const _)).congr he.symm, ?_⟩
  · apply (ae_map_iff hmap
      (measurableSet_eq_fun Complex.continuous_ofReal.measurable measurable_const).compl).mpr
    exact hh.mono fun _ h => h.1
  rw [integral_congr_ae he, integral_sub (by exact hi.add hj) (integrable_const _),
    integral_add hi hj, integral_const, probReal_univ, one_smul, hf, hg]

theorem «exact» (hr : 0 < r) (hr1 : r < 1) (z w : ℂ) :
    (∀ᵐ x : ℝ ∂ν r z, (x:ℂ) ≠ w) ∧
    Integrable (fun x : ℝ => log ‖(x:ℂ) - w‖) (ν r z) ∧
    (∫ x : ℝ, log ‖(x:ℂ) - w‖ ∂ν r z) = G w + B r z w := by
  have he := disk_exact (radial_lt hr hr1 z) (u_ne w) (u_le w)
  rw [J_u, map_mul (starRingEnd ℂ), Complex.conj_ofReal,
    log_mul (by norm_num) (norm_ne_zero_iff.mpr (u_ne w))] at he
  refine ⟨he.1, he.2.1, he.2.2.trans ?_⟩
  unfold G B
  ring

#print axioms RadialBase.disk_exact
#print axioms RadialBase.exact
end RadialBase

