import SweepMobius

/-!
A probability on the real unit interval attached to a point in the
closed unit disk. The image under the Joukowski map of a uniform
circle moved by the disk automorphism has the exact logarithmic
potential computed below, away from the source point.
-/
noncomputable section
open MeasureTheory Filter Real TraceCircleMeasure ChebBernstein SweepMobius
open scoped Classical ComplexConjugate
namespace SweepInterval

variable {u v : ℂ}

def point (u ζ : ℂ) : ℝ := (J (φ u ζ)).re

lemma point_measurable (u : ℂ) : Measurable (point u) := by
  unfold point J φ
  fun_prop

def β (u : ℂ) : Measure ℝ := (ω 0 1).map (point u)

instance (u : ℂ) : IsProbabilityMeasure (β u) :=
  Measure.isProbabilityMeasure_map (point_measurable u).aemeasurable

lemma ae_point (u : ℂ) : ∀ᵐ ζ ∂ω 0 1, point u ζ ∈ Set.Icc (0:ℝ) 1 ∧
    (point u ζ : ℂ) = J (φ u ζ) := by
  filter_upwards [ae_unit u] with ζ hζ
  obtain ⟨x, hx, he⟩ := ChebBernstein.boundary hζ
  simpa only [point, he, Complex.ofReal_re, and_true] using hx

lemma ae_interval (u : ℂ) : ∀ᵐ x ∂β u, x ∈ Set.Icc (0:ℝ) 1 :=
  (ae_map_iff (point_measurable u).aemeasurable measurableSet_Icc).mpr
    ((ae_point u).mono (fun _ h => h.1))

lemma support (u : ℂ) : (β u).support ⊆ Set.Icc (0:ℝ) 1 :=
  Measure.support_subset_of_isClosed isClosed_Icc (ae_interval u)

lemma boundary_dirac (hu : ‖u‖ = 1) : β u = Measure.dirac (J u).re := by
  have he : point u =ᵐ[ω 0 1] (fun _ => (J u).re) :=
    (ae_boundary hu).mono fun _ h => by simp only [point, h]
  rw [β, Measure.map_congr he, Measure.map_const, measure_univ, one_smul]

lemma J_diff (hu : u ≠ 0) (hv : v ≠ 0) :
    J u - J v = (u-v) * (u*v-1) / (4*u*v) := by
  unfold J
  field_simp
  ring

lemma separation (hu : u ≠ 0) (hv : v ≠ 0) (hne : J u ≠ J v) :
    u ≠ v ∧ 1 - u*v ≠ 0 := by
  refine ⟨fun e => hne (congrArg J e), ?_⟩
  intro h
  have he : u*v-1 = 0 := sub_eq_zero.mpr (sub_eq_zero.mp h).symm
  apply hne
  rw [← sub_eq_zero, J_diff hu hv, he, mul_zero, zero_div]

lemma log_identity {a : ℂ} (ha : ‖a‖ = 1) (hv : v ≠ 0)
    (h₁ : a - v ≠ 0) (h₂ : 1 - a*v ≠ 0) :
    J a ≠ J v ∧ log ‖J a - J v‖ =
      log ‖a - v‖ + log ‖1 - a*v‖ - log (4*‖v‖) := by
  have ha' : a ≠ 0 := norm_ne_zero_iff.mp (by rw [ha]; norm_num)
  have hn : ‖J a - J v‖ = ‖a - v‖ * ‖1 - a*v‖ / (4*‖v‖) := by
    rw [J_diff ha' hv, norm_div, norm_mul, norm_mul, norm_mul, ha, mul_one,
      Complex.norm_ofNat, norm_sub_rev (a*v) 1]
  have hl := norm_pos_iff.mpr h₁
  have hr := norm_pos_iff.mpr h₂
  have hv' := norm_pos_iff.mpr hv
  refine ⟨sub_ne_zero.mp (norm_pos_iff.mp (by rw [hn]; positivity)), ?_⟩
  rw [hn, log_div (by positivity) (by positivity), log_mul hl.ne' hr.ne']

theorem potential (hu : u ≠ 0) (hu1 : ‖u‖ ≤ 1) (hv : v ≠ 0) (hv1 : ‖v‖ ≤ 1)
    (hne : J u ≠ J v) :
    (∀ᵐ x : ℝ ∂β u, (x:ℂ) ≠ J v) ∧
    Integrable (fun x : ℝ => log ‖(x:ℂ) - J v‖) (β u) ∧
    (∫ x : ℝ, log ‖(x:ℂ) - J v‖ ∂β u) =
      log ‖1 - conj u * v‖ + log ‖1 - u*v‖ - log (4*‖v‖) := by
  obtain ⟨h₁,h₂⟩ := separation hu hv hne
  obtain ⟨ha,hi,hf⟩ := SweepMobius.first hu1 hv1 h₁
  obtain ⟨hb,hj,hg⟩ := SweepMobius.second hu1 hv1 h₂
  have hh : ∀ᵐ ζ ∂ω 0 1, (point u ζ:ℂ) ≠ J v ∧
      log ‖(point u ζ:ℂ) - J v‖ =
        log ‖φ u ζ - v‖ + log ‖1 - φ u ζ*v‖ - log (4*‖v‖) := by
    filter_upwards [ae_unit u, ae_point u, ha, hb] with ζ hζ hx hy hz
    rw [hx.2]
    exact log_identity hζ hv hy hz
  have hm : Measurable (fun x : ℝ => log ‖(x:ℂ) - J v‖) := by fun_prop
  rw [β, integrable_map_measure hm.aestronglyMeasurable (point_measurable u).aemeasurable,
    integral_map (point_measurable u).aemeasurable hm.aestronglyMeasurable]
  have he : (fun ζ => log ‖(point u ζ:ℂ) - J v‖) =ᵐ[ω 0 1]
      (fun ζ => log ‖φ u ζ - v‖ + log ‖1 - φ u ζ*v‖ - log (4*‖v‖)) :=
    hh.mono fun _ h => h.2
  refine ⟨?_, ((hi.add hj).sub (integrable_const _)).congr he.symm, ?_⟩
  · apply (ae_map_iff (point_measurable u).aemeasurable
      (measurableSet_eq_fun Complex.continuous_ofReal.measurable measurable_const).compl).mpr
    exact hh.mono fun _ h => h.1
  rw [integral_congr_ae he, integral_sub (by exact hi.add hj) (integrable_const _),
    integral_add hi hj, integral_const, probReal_univ, one_smul, hf, hg]

theorem truncated (hu : u ≠ 0) (hu1 : ‖u‖ ≤ 1) (hv : v ≠ 0) (hv1 : ‖v‖ ≤ 1)
    (hne : J u ≠ J v) (n : ℕ) :
    log ‖1 - conj u * v‖ + log ‖1 - u*v‖ - log (4*‖v‖) ≤
      ∫ x : ℝ, log (max (exp (-(n:ℝ))) ‖(x:ℂ) - J v‖) ∂β u := by
  obtain ⟨ha,hi,he⟩ := potential hu hu1 hv hv1 hne
  have hc : Continuous (fun x : ℝ => log (max (exp (-(n:ℝ))) ‖(x:ℂ) - J v‖)) := by
    fun_prop (disch := intro; positivity)
  have hj : IntegrableOn (fun x : ℝ => log (max (exp (-(n:ℝ))) ‖(x:ℂ) - J v‖))
      (Set.Icc (0:ℝ) 1) (β u) := hc.continuousOn.integrableOn_compact isCompact_Icc
  rw [IntegrableOn, Measure.restrict_eq_self_of_ae_mem (ae_interval u)] at hj
  rw [← he]
  apply integral_mono_ae hi hj
  filter_upwards [ha] with x hx
  exact log_le_log (norm_pos_iff.mpr (sub_ne_zero.mpr hx)) (le_max_right _ _)

#print axioms SweepInterval.support
#print axioms SweepInterval.boundary_dirac
#print axioms SweepInterval.potential
#print axioms SweepInterval.truncated
end SweepInterval

