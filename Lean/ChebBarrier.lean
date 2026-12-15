import ChebDegree
import ChebMass
import ChebSlope
import ChebEntire

/-!
Uniform distance from a weighted logarithmic product to an entire field,
up to an arbitrary additive constant. The proof approximates the field,
rather than differentiating an approximation to the logarithmic product.
The degree charged is the sum of the degrees of retained factors.
-/
noncomputable section
open Real MeasureTheory Filter Polynomial TraceRoots TraceCover TraceMajorant TraceChain
open ChebFactors ChebAnchor ChebDegree ChebSlope
open scoped Classical
namespace ChebBarrier

variable {τ : Measure ℝ} [IsProbabilityMeasure τ] [NullSingletonClass τ] {L R t : ℝ}
  {A B : Finset P} {a : P → ℝ} {x y M : ℝ}

def localMass (A : Finset P) (a : P → ℝ) (R : ℝ) : Prop :=
  (1:ℝ)/4 ≤ ∑ i ∈ (TraceOsc.points A).filter (fun i => ‖i.2‖ < R), a i.1

set_option maxHeartbeats 600000 in
theorem polynomial (hR : 1 ≤ R) (hτ : ∀ᵐ x ∂τ, |x| ≤ R)
    (hpot : BoundedPotential τ L) (hL : 0 ≤ L)
    (hn : ∀ p ∈ A, p ≠ 0) (hs : ∀ p ∈ A, (p.aroots ℂ).Nodup)
    (ha : ∀ p ∈ A, 0 ≤ a p) (hm : localMass A a R)
    (b : ℝ) (F : ℝ[X]) (ht : 8 ≤ t)
    (hf : (∫ x, |ChebSlope.rem A a b F x| ∂τ) ≤ (scale t)^2/4) :
    t ≤ 40 * budget R L * ((D A:ℝ) + F.natDegree + 1) := by
  obtain ⟨p,q,hq,hp',hq',hd,he⟩ := ChebSlope.rational a b F hn hs
  have hne : ∀ᵐ x : ℝ ∂τ, q.eval x ≠ 0 := by
    have hn' : ∀ᵐ x : ℝ ∂τ, x ∉ q.roots.toFinset := by
      rw [ae_iff]
      simp only [not_not]
      exact q.roots.toFinset.finite_toSet.measure_zero τ
    filter_upwards [hn'] with x hx
    exact fun eq => hx (Multiset.mem_toFinset.mpr ((mem_roots hq).mpr eq))
  have he' : ∀ᵐ x : ℝ ∂τ, ((ratio p q x:ℝ):ℂ) =
      slope (TraceOsc.points A) (fun i => i.2) (fun i => a i.1) (ChebSlope.ext F) x := by
    filter_upwards [hne,ae_regular hn hs] with x hx hr
    exact he x hx hr
  have hi : Integrable (ChebSlope.rem A a b F) τ :=
    (field_int hτ hpot hn hs a).sub
      (continuous_int hτ (continuous_const.add F.continuous))
  rw [← points_card hs] at hp' hq'
  have hu := obstruction (s:=TraceOsc.points A) (u:=fun i => a i.1)
    (w:=fun i : Σ _ : P, ℂ => i.2) (G:=ChebSlope.ext F) hR hτ hpot hL
    (ChebMass.points_nonneg ha (Finset.Subset.refl A)) hm hq hp' hq' hd he' hi ht hf
  rw [points_card hs,ext_degree] at hu
  apply hu.trans
  have hh : 0 ≤ budget R L := hL.trans (budget_ge hR L)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hl := (natDegree_derivative_le F).trans (Nat.sub_le _ _)
  exact add_le_add_left (add_le_add_right (Nat.cast_le.mpr hl) _) _

def diff (A : Finset P) (a : P → ℝ) (b : ℝ) (F : ℂ → ℂ) (x : ℝ) :=
  field A a x - (b + (F (x:ℂ)).re)

lemma diff_int (hτ : ∀ᵐ x ∂τ, |x| ≤ R) (hpot : BoundedPotential τ L)
    (hn : ∀ p ∈ A, p ≠ 0) (hs : ∀ p ∈ A, (p.aroots ℂ).Nodup)
    (a : P → ℝ) (b : ℝ) {F : ℂ → ℂ} (hF : Differentiable ℂ F) :
    Integrable (diff A a b F) τ :=
  (field_int hτ hpot hn hs a).sub (continuous_int hτ
    (continuous_const.add (Complex.continuous_re.comp (hF.continuous.comp Complex.continuous_ofReal))))

lemma room {k n : ℝ} (hn : 1 ≤ n) :
    2 * exp (-(40*k+8)*n) ≤ (scale ((80*k+8)*n))^2/4 := by
  rw [scale, sq, ← exp_add, le_div_iff₀ (by norm_num : (0:ℝ) < 4)]
  have he : 8 ≤ exp (4*n) := by
    have hp : 0 ≤ 4*n := by linarith
    have hu := pow_div_factorial_le_exp (4*n) hp 2
    norm_num at hu
    nlinarith
  have he' := mul_le_mul_of_nonneg_right he (exp_pos (-(40*k+8)*n)).le
  rw [← exp_add] at he'
  rw [show -((80*k+8)*n/4) + -((80*k+8)*n/4) = 4*n + -(40*k+8)*n by ring]
  linarith

theorem poly_transfer (hR : 1 ≤ R) (hτ : ∀ᵐ x ∂τ, |x| ≤ R)
    (hpot : BoundedPotential τ L) (hL : 0 ≤ L)
    (hn : ∀ p ∈ A, p ≠ 0) (hs : ∀ p ∈ A, (p.aroots ℂ).Nodup)
    (ha : ∀ p ∈ A, 0 ≤ a p) (hm : localMass A a R)
    (b : ℝ) {F : ℂ → ℂ} (hF : Differentiable ℂ F) {n : ℕ} (hd : D A + 1 ≤ n)
    {Q : ℝ[X]} (hq : Q.natDegree ≤ n)
    (hu : ∀ x : ℝ, |x| ≤ R →
      |(F (x:ℂ)).re - Q.eval x| ≤ exp (-(40*budget R L+8)*n)) :
    exp (-(40*budget R L+8)*n) < ∫ x, |diff A a b F x| ∂τ := by
  let k := budget R L
  have hk : 0 ≤ k := hL.trans (budget_ge hR L)
  let ε := exp (-(40*k+8)*n)
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast Nat.le_trans (by omega : 1 ≤ D A + 1) hd
  have hi := (diff_int hτ hpot hn hs a b hF).abs
  have hj : Integrable (ChebSlope.rem A a b Q) τ :=
    (field_int hτ hpot hn hs a).sub
      (continuous_int hτ (continuous_const.add Q.continuous))
  have hab : ∀ᵐ x ∂τ, |ChebSlope.rem A a b Q x| ≤ |diff A a b F x| + ε := by
    filter_upwards [hτ] with x hx
    have hh := abs_add_le (diff A a b F x) ((F (x:ℂ)).re - Q.eval x)
    apply le_trans _ (add_le_add_right (hu x hx) _)
    rwa [show ChebSlope.rem A a b Q x = diff A a b F x + ((F (x:ℂ)).re - Q.eval x)
      by unfold ChebSlope.rem diff; ring]
  by_contra! he
  have ht := integral_mono_ae hj.abs (hi.add (integrable_const ε)) hab
  simp only [Pi.add_apply] at ht
  rw [integral_add hi (integrable_const ε),integral_const,probReal_univ,one_smul] at ht
  have ht' : (∫ x, |ChebSlope.rem A a b Q x| ∂τ) ≤ 2*ε := by
    change _ ≤ ε at he
    linarith
  have h8 : 8 ≤ (80*k+8)*n := by nlinarith
  have hl := polynomial hR hτ hpot hL hn hs ha hm b Q h8 (ht'.trans (room (k:=k) hn'))
  have hsize : (D A:ℝ) + Q.natDegree + 1 ≤ 2*n := by
    have hh : (D A:ℝ)+1 ≤ n := by exact_mod_cast hd
    linarith [show (Q.natDegree:ℝ) ≤ n by exact_mod_cast hq]
  change _ ≤ 40*k*_ at hl
  linarith [mul_le_mul_of_nonneg_left hsize hk]


/-- Uniform over the test probability, the poles, weights and the additive
constant. The exponent depends only on the fixed potential bound, the
disk and the field. -/
theorem entire {F : ℂ → ℂ} (hF : Differentiable ℂ F) (hR : 1 ≤ R) (hL : 0 ≤ L) :
    ∃ C : ℝ, 0 < C ∧ ∀ (τ : Measure ℝ) [IsProbabilityMeasure τ] [NullSingletonClass τ],
      (∀ᵐ x ∂τ, |x| ≤ R) → BoundedPotential τ L →
      ∀ (A : Finset P) (a : P → ℝ) (b : ℝ),
      (∀ p ∈ A, p ≠ 0) → (∀ p ∈ A, (p.aroots ℂ).Nodup) →
      (∀ p ∈ A, 0 ≤ a p) → localMass A a R →
      exp (-C*((D A:ℝ)+1)) < ∫ x, |diff A a b F x| ∂τ := by
  let c := 40 * budget R L + 8
  have hc : 0 < c := by
    have := hL.trans (budget_ge hR L)
    unfold c
    positivity
  obtain ⟨N,hN⟩ := eventually_atTop.mp (ChebEntire.approx hF R c hR hc)
  refine ⟨c*(N+1:ℝ),by positivity,?_⟩
  intro τ _ _ hτ hpot A a b hn hs ha hm
  let n := N+(D A+1)
  obtain ⟨Q,hq,hu⟩ := hN n (Nat.le_add_right _ _)
  have hl := poly_transfer hR hτ hpot hL hn hs ha hm b hF (Nat.le_add_left _ _) hq hu
  apply lt_of_le_of_lt _ hl
  rw [exp_le_exp]
  change -(c*((N:ℝ)+1))*((D A:ℝ)+1) ≤ -c*(n:ℝ)
  unfold n
  push_cast
  linarith [show 0 ≤ c*(N:ℝ)*(D A:ℝ) by positivity]

/-- Every sublist of mass at least one half pays a uniform exponential
price in total degree. No mutual coprimality, irreducibility or lower
bounds on the individual positive weights are required. -/
theorem interval {F : ℂ → ℂ} (hF : Differentiable ℂ F)
    (hxy : x < y) (hL : 0 ≤ L) (M : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (τ : Measure ℝ) [IsProbabilityMeasure τ] [NullSingletonClass τ],
      (∀ᵐ z ∂τ, z ∈ Set.Icc x y) → BoundedPotential τ L →
      ∀ (A : Finset P) (a : P → ℝ), (∀ p ∈ A, p ≠ 0) →
      (∀ p ∈ A, (p.aroots ℂ).Nodup) → (∀ p ∈ A, 0 ≤ a p) →
      mass A a = 1 → (∀ z ∈ Set.Icc x y, regular A z → field A a z ≤ M) →
      ∀ B ⊆ A, (1:ℝ)/2 ≤ mass B a → ∀ b : ℝ,
      exp (-C*((D B:ℝ)+1)) < ∫ z, |diff B a b F z| ∂τ := by
  obtain ⟨C,hC,h⟩ := entire hF (ChebMass.radius_one x y M) hL
  refine ⟨C,hC,?_⟩
  intro τ _ _ hτ hpot A a hn hs ha hm hu B hb hmass b
  exact h τ (hτ.mono (fun _ hz => ChebMass.contains hz)) hpot B a b
    (fun p hp => hn p (hb hp)) (fun p hp => hs p (hb hp)) (fun p hp => ha p (hb hp))
    (ChebMass.local_mass hxy hn hs ha hm hu hb hmass)

#print axioms polynomial
#print axioms poly_transfer
#print axioms entire
#print axioms interval
end ChebBarrier
end
