import ChebBarrier
import ChebBudget
import ChebCut
import ChebDyadic
import ChebGood

/-!
Stability for entire external fields on intervals, with an explicit
hypothesis on finite regularized upper bounds. In particular the
weights, degrees, height and measure may all vary with the accuracy.
-/
noncomputable section
open Real MeasureTheory TraceBridge TraceChain TraceRoots TraceMajorant TraceEmbedding
open scoped Classical
namespace ChebStability

def field (F : ℂ → ℂ) (x : ℝ) := (F (x:ℂ)).re

structure Witness (x y : ℝ) (F : ℂ → ℂ) (b C M : ℝ) where
  A : Finset P
  a : P → ℝ
  nonzero : ∀ p ∈ A, p ≠ 0
  simple : ∀ p ∈ A, (p.aroots ℂ).Nodup
  sep : Separated A
  pos : ∀ p ∈ A, 0 < a p
  deg : ∀ p ∈ A, 0 < p.natDegree
  unit : mass A a = 1
  upper : ∀ z ∈ Set.Icc x y, regular A z → ChebFactors.field A a z ≤ M
  cut : ∀ z ∈ Set.Icc x y, ∀ r : ℝ, 0 < r → r ≤ 1 →
    ∑ p ∈ A, a p * truncated p z r ≤ field F z - b + C*r

variable {F : ℂ → ℂ} {x y b C M H U e s K E : ℝ} {μ : Measure ℝ}

lemma continuous_field (hF : Differentiable ℂ F) : Continuous (field F) :=
  Complex.continuous_re.comp (hF.continuous.comp Complex.continuous_ofReal)

/-- Small mass at the deleted end, when the shifted energy has not
already fallen below the target. -/
lemma half {m : ℝ} (hs : 100000 ≤ s) (hc : C ≤ s) (hE : 1 ≤ s*E)
    (he : e ≤ exp (-s)) (hm : 0 ≤ m) (hu : m*E ≤ 2*(C+s)*exp (-s)+2*e) :
    m ≤ 1/2 := by
  have hs' : 0 < s := by linarith
  have hv : m ≤ 6*s^2*exp (-s) := by
    have hz : m*E ≤ 6*s*exp (-s) := by
      linarith [mul_le_mul_of_nonneg_right hc (exp_pos (-s)).le,
        mul_le_mul_of_nonneg_right hs (exp_pos (-s)).le,exp_pos (-s)]
    linarith [mul_le_mul_of_nonneg_left hz hs'.le,mul_le_mul_of_nonneg_left hE hm]
  have hh := pow_div_factorial_le_exp s hs'.le 3
  norm_num at hh
  have hi : 12*s^2 ≤ exp s := by
    linarith [mul_le_mul_of_nonneg_right hs (sq_nonneg s),sq_nonneg s]
  have ht := mul_le_mul_of_nonneg_right hi (exp_pos (-s)).le
  rw [← exp_add,add_neg_cancel,exp_zero] at ht
  linarith

def Barrier (x y : ℝ) (F : ℂ → ℂ) (M U K : ℝ) : Prop :=
  ∀ (τ : Measure ℝ) [IsProbabilityMeasure τ] [NullSingletonClass τ],
    (∀ᵐ z ∂τ, z ∈ Set.Icc x y) → TraceCover.BoundedPotential τ (ChebGood.bound x y U) →
    ∀ (A : Finset P) (a : P → ℝ), (∀ p ∈ A, p ≠ 0) →
    (∀ p ∈ A, (p.aroots ℂ).Nodup) → (∀ p ∈ A, 0 ≤ a p) →
    mass A a = 1 → (∀ z ∈ Set.Icc x y, regular A z → ChebFactors.field A a z ≤ M) →
    ∀ B ⊆ A, (1:ℝ)/2 ≤ mass B a → ∀ b : ℝ,
    exp (-K*((D B:ℝ)+1)) < ∫ z, |ChebBarrier.diff B a b F z| ∂τ

lemma exists_barrier (hxy : x < y) (hF : Differentiable ℂ F) (M U : ℝ) :
    ∃ K : ℝ, 0 < K ∧ Barrier x y F M U K :=
  ChebBarrier.interval hF hxy (ChebGood.bound_nonneg x y U) M

lemma degree_bound (hxy : x < y) (hF : Differentiable ℂ F) (hB : Barrier x y F M U K)
    (w : Witness x y F b C M) (hc : 0 ≤ C) (hK : ∀ᵐ z ∂μ, z ∈ Set.Icc x y)
    (hH : 0 ≤ H) (hh : H ≤ U) (ht : ChebEnergy.Tests μ H)
    (he : 0 ≤ e) (hnear : (∫ z, field F z ∂μ) - b + H ≤ e)
    (hs : 100000 ≤ s) (hcs : C ≤ s)
    (hE : 1 ≤ s*(energy μ+2*H)) (he' : e ≤ exp (-s)) :
    s ≤ 2*K*((D (keep w.A w.a s):ℝ)+1) := by
  have := ht.1
  obtain ⟨hd,hi,hfirst,_,hp,hn,hτ,hg⟩ := ChebGood.good hxy hK hH hh ht
  let B := keep w.A w.a s
  have hb : B ⊆ w.A := keep_sub _ _ _
  have hs' : 0 ≤ s := by linarith
  have hu := fun S hS r hr hr1 => ChebCut.mixed_le (continuous_field hF) hK ht w.nonzero
    w.simple w.pos w.unit hnear w.cut (B:=S) hS (r:=r) hr hr1
  have hdel := ChebBudget.tail_energy hi hfirst w.nonzero w.simple w.sep w.pos w.deg w.unit
    he hc hu (show w.A \ B ⊆ w.A from Finset.sdiff_subset) hs' (omitted_small w.pos hs')
  have hm : 0 ≤ mass (w.A \ B) w.a := Finset.sum_nonneg
    (fun p h => mul_nonneg (w.pos p (Finset.mem_sdiff.mp h).1).le (Nat.cast_nonneg _))
  have hmass : (1:ℝ)/2 ≤ mass B w.a := by
    have hm' : mass (w.A \ B) w.a + mass B w.a = 1 := (Finset.sum_sdiff hb).trans w.unit
    linarith [half hs hcs hE he' hm hdel]
  let c := -b + H*mass (w.A \ B) w.a
  let f := ChebBarrier.diff B w.a c F
  have hL := ChebCut.tail_L1 (continuous_field hF) hK ht w.nonzero w.simple w.pos w.unit
    hnear w.cut hc hH hb hs'
  have hsmall : 2*(∫ z, |f z| ∂μ) ≤ (TraceCover.scale s)^2/4 := by
    apply small_margin hs hcs hE he' hm hdel
    change (∫ z, |f z| ∂μ) ≤ e + 2*C*exp (-s) + 4*s*mass (w.A \ B) w.a at hL
    linarith
  have hfi : Integrable f μ := by
    have h := (ChebCut.gap_bound (continuous_field hF) hK ht w.nonzero w.pos w.unit hnear hb).1.neg
    apply h.congr
    exact Filter.Eventually.of_forall fun z => neg_sub _ _
  have hl := hB _ hτ hg.bound w.A w.a w.nonzero w.simple
    (fun p h => (w.pos p h).le) w.unit w.upper B hb hmass c
  have hh' := hl.trans_le ((hg.transfer f hfi).2.trans hsmall)
  rw [TraceCover.scale,sq,← exp_add] at hh'
  have hlog := exp_lt_exp.mp (hh'.trans_le (div_le_self (exp_pos _).le (by norm_num)))
  change s ≤ 2*K*((D B:ℝ)+1)
  linarith


/-- No energy comparison, lower energy estimate or derivative bound is
required as an extra hypothesis. One regularized witness suffices. -/
theorem finite (hxy : x < y) (hF : Differentiable ℂ F) (hB : Barrier x y F M U K)
    (hK : 0 < K) (w : Witness x y F b C M) (hc : 0 ≤ C)
    (hμ : ∀ᵐ z ∂μ, z ∈ Set.Icc x y)
    (hH : 0 ≤ H) (hh : H ≤ U) (ht : ChebEnergy.Tests μ H)
    (he : 0 ≤ e) (hnear : (∫ z, field F z ∂μ) - b + H ≤ e)
    (hs : 100000 ≤ s) (hcs : C ≤ s) (n : ℕ) (hn : (n:ℝ) ≤ s)
    (he' : e ≤ exp (-2*(s*2^n))) :
    (n:ℝ)*(energy μ+2*H) ≤ 1+144*(2*K)*(2*(1+C)+1+(energy μ+2*H)) := by
  have := ht.1
  obtain ⟨hd,hi,hfirst,hE,_⟩ := ChebGood.good hxy hμ hH hh ht
  apply ChebDyadic.unconditional w.pos (show 0 ≤ 2*K by positivity) hc hE hs hcs n hn he'
  · intro B hb heB
    exact ChebBudget.retained_energy hi hfirst w.nonzero w.simple w.sep w.pos w.deg w.unit
      he hc (fun _ hS _ hr hr1 => ChebCut.mixed_le (continuous_field hF) hμ ht w.nonzero
        w.simple w.pos w.unit hnear w.cut hS hr hr1) hb heB
  exact fun _ h₁ h₂ h₃ h₄ => degree_bound hxy hF hB w hc hμ hH hh ht he hnear h₁ h₂ h₃ h₄

def Sharp (x y : ℝ) (F : ℂ → ℂ) (D C M : ℝ) : Prop :=
  ∀ b : ℝ, b < D → Nonempty (Witness x y F b C M)

variable {d δ : ℝ}

/-- A uniform estimate at the scale exp(-2 s 2^n)/2. -/
theorem rate (hxy : x < y) (hF : Differentiable ℂ F) (hB : Barrier x y F M U K)
    (hK : 0 < K) (hw : Sharp x y F d C M) (hc : 0 ≤ C)
    (hμ : ∀ᵐ z ∂μ, z ∈ Set.Icc x y) (hH : 0 ≤ H) (hh : H ≤ U)
    (ht : ChebEnergy.Tests μ H) (hs : 100000 ≤ s) (hcs : C ≤ s)
    (n : ℕ) (hn : (n:ℝ) ≤ s)
    (hnear : (∫ z, field F z ∂μ) + H ≤ d + exp (-2*(s*2^n))/2) :
    (n:ℝ)*(energy μ+2*H) ≤ 1+144*(2*K)*(2*(1+C)+1+(energy μ+2*H)) := by
  let e := exp (-2*(s*2^n))
  have he : 0 < e := exp_pos _
  obtain ⟨w⟩ := hw (d-e/2) (by linarith)
  exact finite hxy hF hB hK w hc hμ hH hh ht he.le (by unfold e; linarith)
    hs hcs n hn le_rfl

theorem vanishing (hxy : x < y) (hF : Differentiable ℂ F)
    (hw : Sharp x y F d C M) (hc : 0 ≤ C)
    (hμ : ∀ᵐ z ∂μ, z ∈ Set.Icc x y) (hH : 0 ≤ H)
    (ht : ChebEnergy.Tests μ H) (hnear : (∫ z, field F z ∂μ) + H ≤ d) :
    energy μ + 2*H = 0 := by
  have := ht.1
  have hE := (ChebGood.good hxy hμ hH le_rfl ht).2.2.2.1
  obtain ⟨K,hK,hB⟩ := exists_barrier hxy hF M H
  apply le_antisymm _ hE
  by_contra! he
  obtain ⟨n,hn⟩ := exists_nat_gt ((1+144*(2*K)*(2*(1+C)+1+(energy μ+2*H)))/(energy μ+2*H))
  let s := max (max 100000 C) (n:ℝ)
  have hs : 100000 ≤ s := (le_max_left _ _).trans (le_max_left _ _)
  have hs' : C ≤ s := (le_max_right _ _).trans (le_max_left _ _)
  exact ((div_lt_iff₀ he).mp hn).not_ge (rate hxy hF hB hK hw hc hμ hH le_rfl ht hs hs'
    n (le_max_right _ _) (hnear.trans (le_add_of_nonneg_right (by positivity))))

#print axioms degree_bound
#print axioms finite
#print axioms rate
#print axioms vanishing
end ChebStability
end
