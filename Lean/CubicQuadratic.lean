import CubicKernel
import CubicPairs

/-!
For a quadratic with a nonreal conjugate pair, the diagonal and
off-diagonal entries of the swept logarithmic kernel coincide.
The exact self-test is half the logarithmic discriminant plus a
strictly positive Green correction.
-/
noncomputable section
open Real Polynomial TraceRoots TraceNormalize ChebUnit
open SweepBase SweepHeight RadialBase CubicKernel
open scoped Classical ComplexConjugate
namespace CubicQuadratic

variable {p : P} {z : ℂ}

lemma conj_u (hu : ‖u z‖ < 1) : u (conj z) = conj (u z) := by
  have hn : conj (u z) ≠ 0 := by
    rw [← norm_ne_zero_iff,Complex.norm_conj]
    exact norm_ne_zero_iff.mpr (u_ne z)
  apply CubicDisk.unique hn (by rwa [Complex.norm_conj])
  simpa [ChebBernstein.J,map_ofNat] using congrArg (conj : ℂ → ℂ) (J_u z)

lemma dist (hz : z.im ≠ 0) : z ≠ conj z := by
  intro h
  have he := congrArg Complex.im h
  rw [Complex.conj_im] at he
  exact hz (by linarith)

lemma reduction (hp : Factor p) (hn : ∀ x ∈ I, aeval (x:ℂ) p ≠ 0)
    (hd : p.natDegree = 2) (hr : rootsOf p = {z,conj z}) (hz : z.im ≠ 0) :
    self p - log |(p.discr : ℝ)|/2 =
      G z + G (conj z) + B 1 z (conj z) - log ‖z-conj z‖ := by
  have hu := off hn (z:=z) (by simp [hr])
  have h₁ (w : ℂ) : B 1 (conj z) w = B 1 z w := by
    simp only [B,conj_u hu,starRingEnd_self_apply]
    rw [add_comm]
  have h₂ : B 1 z z = B 1 z (conj z) := by rw [CubicPairs.symm z (conj z),h₁]
  have he : z ∉ ({conj z} : Finset ℂ) := by simp [dist hz]
  rw [formula hp hn,H,ChebOrbit.log_discr hp,hd,hr]
  simp only [Nat.cast_ofNat,Finset.sum_insert he,Finset.sum_singleton,h₁,h₂,
    sub_self,norm_zero,log_zero,norm_sub_rev (conj z) z]
  ring

theorem identity (hp : Factor p) (hn : ∀ x ∈ I, aeval (x:ℂ) p ≠ 0)
    (hd : p.natDegree = 2) (hr : rootsOf p = {z,conj z}) (hz : z.im ≠ 0) :
    self p = log |(p.discr : ℝ)|/2 + log ‖1-(u z)^2‖ - log ‖u z-conj (u z)‖ := by
  have hu := off hn (z:=z) (by simp [hr])
  have h := reduction hp hn hd hr hz
  have he := SweepKernel.log_identity (dist hz)
  have hl : ‖1 - conj (u z) * u (conj z)‖ = ‖1-(u z)^2‖ := by
    rw [conj_u hu,← Complex.norm_conj (1 - conj (u z)*conj (u z)),map_sub,map_one,
      map_mul,starRingEnd_self_apply,sq]
  rw [B,Complex.ofReal_one,one_mul,one_mul,hl,G,G] at h
  rw [log_mul (by norm_num) (norm_ne_zero_iff.mpr (u_ne _)),G] at he
  rw [← conj_u hu]
  linarith

theorem strong (hp : Factor p) (hn : ∀ x ∈ I, aeval (x:ℂ) p ≠ 0)
    (hd : p.natDegree = 2) (hr : rootsOf p = {z,conj z}) (hz : z.im ≠ 0) :
    log |(p.discr : ℝ)|/2 + defect z * defect (conj z)/8 ≤ self p := by
  have h := reduction hp hn hd hr hz
  have he := SweepKernel.mobius (dist hz)
  rw [B,Complex.ofReal_one,one_mul,one_mul,G,G] at h
  rw [log_mul (by norm_num) (norm_ne_zero_iff.mpr (u_ne _)),G] at he
  linarith

theorem positive (hp : Factor p) (hn : ∀ x ∈ I, aeval (x:ℂ) p ≠ 0)
    (hd : p.natDegree = 2) (hr : rootsOf p = {z,conj z}) (hz : z.im ≠ 0) :
    0 < self p := by
  have hc : 0 ≤ log |(p.discr : ℝ)| := log_nonneg (by
    exact_mod_cast Int.one_le_abs (ChebOrbit.discr_ne hp))
  have hu (w : ℂ) (hw : w ∈ rootsOf p) : 0 < defect w := by
    rw [defect]
    nlinarith [off hn hw,norm_nonneg (u w)]
  have hl := hu z (by simp [hr])
  have hr' := hu (conj z) (by simp [hr])
  exact lt_of_lt_of_le (by positivity) (strong hp hn hd hr hz)

theorem nonneg (hp : Factor p) (hn : ∀ x ∈ I, aeval (x:ℂ) p ≠ 0)
    (hd : p.natDegree = 2) (hr : rootsOf p = {z,conj z}) (hz : z.im ≠ 0) :
    0 ≤ self p := (positive hp hn hd hr hz).le

#print axioms reduction
#print axioms identity
#print axioms strong
#print axioms positive
#print axioms nonneg
end CubicQuadratic
