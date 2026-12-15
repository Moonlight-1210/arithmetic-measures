import LocalLayers
import RadialRefund

/-!
The first residue layer bounds the number of p-adically rational
conjugates by the discriminant. The estimates below also allow a
moving prime when its size is small relative to the degree and the
normalized discriminant.
-/
noncomputable section
open Real Filter TraceRoots TraceNormalize LocalLayers
open scoped Classical Topology
namespace LocalScarcity

variable {R : P} {C : ℝ}

lemma positive (p : Nat.Primes) : 0 < log (p.val:ℝ) :=
  log_pos (by exact_mod_cast p.property.one_lt)

theorem square (hR : Factor R) (p : Nat.Primes) :
    (k R p : ℝ)^2 ≤ ((p.val : ℝ)+1) *
      (k R p + log |(R.discr:ℝ)| / log (p.val:ℝ)) := by
  have hl := LocalLayers.bound hR {p} (fun _ => 1)
  simp only [Finset.sum_singleton,← geometric,Finset.sum_range_one,m,pow_zero,mul_one,
    Nat.cast_add,Nat.cast_one,one_mul,one_div,inv_mul_eq_div] at hl
  have hh := (le_div_iff₀' (positive p)).mpr hl
  rw [← div_le_iff₀' (by positivity : 0 < (p.val:ℝ)+1)]
  linarith

lemma disc_le (hR : Factor R) : LocalPlaces.disc R ≤ RadialRefund.rebate R := by
  unfold LocalPlaces.disc RadialRefund.rebate
  have hn := TraceArcsine.lead_nonneg hR.irred.ne_zero
  exact (div_le_div_of_nonneg_right (le_add_of_nonneg_right (by positivity))
    (sq_nonneg _)).trans (le_add_of_nonneg_right (by positivity))

theorem bound (hR : Factor R)
    (hc : RadialRefund.rebate R ≤ (2*log (R.natDegree:ℝ) + C) / R.natDegree)
    (p : Nat.Primes) :
    (k R p:ℝ)^2 ≤ ((p.val:ℝ)+1) * R.natDegree *
      (1 + (2*log (R.natDegree:ℝ) + C) / log (p.val:ℝ)) := by
  have hd := ChebOrbit.pos hR
  have hg := (div_le_iff₀ (pow_pos hd 2)).mp ((disc_le hR).trans hc)
  rw [sq,← mul_assoc,div_mul_cancel₀ _ hd.ne'] at hg
  have hk : (k R p:ℝ) ≤ R.natDegree := by exact_mod_cast k_le hR p
  apply (square hR p).trans
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (add_le_add hk (div_le_div_of_nonneg_right hg (positive p).le)).trans_eq ?_
  ring

theorem ratio (hR : Factor R) (p : Nat.Primes) :
    (k R p:ℝ) / R.natDegree ≤ ((p.val:ℝ)+1) / R.natDegree +
      sqrt (((p.val:ℝ)+1) * LocalPlaces.disc R / log (p.val:ℝ)) := by
  have hd := ChebOrbit.pos hR
  rcases le_total (k R p:ℝ) ((p.val:ℝ)+1) with h|h
  · exact (div_le_div_of_nonneg_right h hd.le).trans (le_add_of_nonneg_right (sqrt_nonneg _))
  rw [← sub_le_iff_le_add',← sub_div]
  apply Real.le_sqrt_of_sq_le
  rw [div_pow,LocalPlaces.disc]
  have he : ((p.val:ℝ)+1) * (log |(R.discr:ℝ)| / (R.natDegree:ℝ)^2) / log p.val =
      (((p.val:ℝ)+1) * (log |(R.discr:ℝ)| / log p.val)) / (R.natDegree:ℝ)^2 := by ring
  rw [he]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  linarith [square hR p,mul_le_mul_of_nonneg_left h
    (show (0:ℝ) ≤ (p.val:ℝ)+1 by positivity)]

variable {r : ℕ → P}

theorem moving (hr : ∀ n, Factor (r n)) (p : ℕ → Nat.Primes)
    (hd : Tendsto (fun n => (((p n).val:ℝ)+1)/(r n).natDegree) atTop (𝓝 0))
    (ht : Tendsto (fun n => (((p n).val:ℝ)+1)*LocalPlaces.disc (r n)/log ((p n).val:ℝ))
      atTop (𝓝 0)) :
    Tendsto (fun n => (k (r n) (p n):ℝ)/(r n).natDegree) atTop (𝓝 0) := by
  have hu := hd.add ht.sqrt
  rw [sqrt_zero,add_zero] at hu
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu
    (fun n => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    (fun n => ratio (hr n) (p n))

theorem limit (hr : ∀ n, Factor (r n))
    (hd : Tendsto (fun n => ((r n).natDegree:ℝ)) atTop atTop)
    (ht : Tendsto (fun n => LocalPlaces.disc (r n)) atTop (𝓝 0))
    (p : Nat.Primes) :
    Tendsto (fun n => (k (r n) p:ℝ)/(r n).natDegree) atTop (𝓝 0) := by
  refine moving hr (fun _ => p) (tendsto_const_nhds.div_atTop hd) ?_
  simpa only [mul_zero,zero_div] using
    (ht.const_mul ((p.val:ℝ)+1)).div_const (log (p.val:ℝ))

theorem small {F : ℂ → ℂ} (hF : Differentiable ℂ F)
    (hr : ∀ n, Factor (r n)) (hinj : Function.Injective r)
    (ht : Tendsto (fun n => SweepLimit.score F (r n)) atTop (𝓝 (ChebUnit.value F)))
    (p : Nat.Primes) :
    Tendsto (fun n => (k (r n) p:ℝ)/(r n).natDegree) atTop (𝓝 0) :=
  limit hr (LocalPlaces.small hF hr hinj ht).1 (LocalPlaces.small hF hr hinj ht).2 p

#print axioms square
#print axioms LocalScarcity.bound
#print axioms ratio
#print axioms moving
#print axioms limit
#print axioms small
end LocalScarcity
