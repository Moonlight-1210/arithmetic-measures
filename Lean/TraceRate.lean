import TraceClosure

/-!
Uniform double-logarithmic energy estimate for a near-minimizer.

The finite theorem needs one explicit ordinary minorant. The limiting
form assumes ordinary dual approximation at a real number L. Neither
theorem assumes that an optimizer exists or that the given probability
has nonnegative energy. First moments need only be bounded, not supports.
-/
noncomputable section
open MeasureTheory Real Filter TraceRoots TraceCover TraceBridge TraceChain TraceEmbedding
open scoped Classical
namespace TraceRate

def mean (μ : Measure ℝ) := ∫ x : ℝ, x ∂μ

def scale₀ := max 100000 TraceSupport.C

def δ₀ := exp (-4*scale₀^2)

def uniform (R : ℝ) := 14 + 200*TraceOsc.H + 12*R

def constant (R : ℝ) := 4 + 8*R + 11520*uniform R*(cost+2*R)

def SharpAt (L : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ (A : Finset P) (a : P → ℝ) (b : ℝ),
    TraceArcsine.Ordinary A a b ∧ (∀ p ∈ A, 0 < a p) ∧ (∀ p ∈ A, 0 < p.natDegree) ∧
    Separated A ∧ L-ε ≤ b

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] [NullSingletonClass μ]
variable {R s δ L : ℝ}

lemma threshold : 100000 ≤ scale₀ := le_max_left _ _

lemma small_pos : 0 < δ₀ := exp_pos _

lemma small_le : δ₀ ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [sq_nonneg scale₀])

lemma cost_pos : 0 ≤ cost := by
  unfold cost
  have := TraceSupport.C_nn
  positivity

lemma uniform_nn (hR : 0 ≤ R) : 0 ≤ uniform R := by
  unfold uniform
  have := TraceOsc.H_pos
  positivity

lemma four_le (hR : 0 ≤ R) : 4 ≤ constant R := by
  have h₁ := uniform_nn hR
  have h₂ := cost_pos
  unfold constant
  linarith [show 0 ≤ 11520*uniform R*(cost+2*R) by positivity]

omit [IsProbabilityMeasure μ] [NullSingletonClass μ] in
lemma abs_mean (hm : TraceSupport.Arithmetic μ) : (∫ x : ℝ, |x| ∂μ) = mean μ :=
  integral_congr_ae (hm.nonnegative.mono fun _ hx => abs_of_nonneg hx)

omit [IsProbabilityMeasure μ] [NullSingletonClass μ] in
lemma mean_nn (hm : TraceSupport.Arithmetic μ) : 0 ≤ mean μ :=
  integral_nonneg_of_ae hm.nonnegative

omit [NullSingletonClass μ] in
lemma loss_le (hm : TraceSupport.Arithmetic μ) (hi : TraceGood.finiteLog μ) :
    energy μ + TraceGood.total μ ≤ 2*mean μ := by
  have hf := hm.first.abs
  have h₁ : Integrable (fun u : ℝ×ℝ => log |u.1-u.2|) (μ.prod μ) := hi
  have h₂ := TraceGood.integrable_loss hi
  have h₃ : Integrable (fun u : ℝ×ℝ => log |u.1-u.2| + loss (u.2-u.1)) (μ.prod μ) :=
    h₁.add h₂
  have h₄ : Integrable (fun u : ℝ×ℝ => |u.1| + |u.2|) (μ.prod μ) :=
    (hf.comp_fst μ).add (hf.comp_snd μ)
  have he (u : ℝ×ℝ) : log |u.1-u.2| + loss (u.2-u.1) ≤ |u.1|+|u.2| := by
    rw [loss,abs_sub_comm u.2 u.1,add_max]
    exact max_le (by linarith [Real.log_le_self (abs_nonneg (u.1-u.2)),abs_sub u.1 u.2])
      (by linarith [abs_nonneg u.1,abs_nonneg u.2])
  have hh := integral_mono h₃ h₄ he
  rw [integral_add h₁ h₂,integral_add (hf.comp_fst μ) (hf.comp_snd μ),
    integral_fun_fst (fun x : ℝ => |x|),integral_fun_snd (fun x : ℝ => |x|),
    probReal_univ,one_smul,abs_mean hm] at hh
  exact hh.trans (by rw [two_mul])

omit [NullSingletonClass μ] in
lemma uniform_bound (hm : TraceSupport.Arithmetic μ) (hi : TraceGood.finiteLog μ)
    (he : 0 ≤ energy μ) (hR : mean μ ≤ R) {τ : Measure ℝ} [IsProbabilityMeasure τ]
    (hg : GoodPart μ τ (TraceGood.K μ)) :
    TraceOsc.bound τ (TraceGood.K μ) ≤ uniform R := by
  obtain ⟨ht,ht'⟩ := hg.transfer _ hm.first
  change (∫ x : ℝ, |x| ∂τ) ≤ 2*(∫ x : ℝ, |x| ∂μ) at ht'
  rw [abs_mean hm] at ht'
  unfold TraceOsc.bound TraceOsc.M TraceGood.K TraceGood.level uniform
  rw [integral_add (integrable_const _) ht.abs,integral_const,probReal_univ,one_smul]
  linarith [loss_le hm hi]

lemma choose_scale (hδ : 0 < δ) (hsmall : δ ≤ δ₀) :
    ∃ s : ℝ, scale₀ ≤ s ∧ δ = exp (-4*s^2) ∧ log (1/δ) = 4*s^2 := by
  have h₁ := Real.log_le_log hδ hsmall
  rw [δ₀,Real.log_exp] at h₁
  have hp : 0 ≤ -log δ := by linarith [sq_nonneg scale₀]
  let s := √(-log δ)/2
  have he : 4*s^2 = -log δ := by
    unfold s
    linarith [Real.sq_sqrt hp]
  refine ⟨s,le_of_sq_le_sq (by linarith) (by unfold s; positivity),?_,?_⟩
  · rw [show -4*s^2 = log δ by linarith,Real.exp_log hδ]
  rw [one_div,Real.log_inv,he]

lemma loglog_pos (hδ : 0 < δ) (hsmall : δ ≤ δ₀) :
    0 < log (log (1/δ)) := by
  obtain ⟨s,hs,_,he⟩ := choose_scale hδ hsmall
  rw [he]
  apply Real.log_pos
  have h : 1 < s := by linarith [threshold]
  nlinarith

lemma choose_count (hs : 1 ≤ s) :
    ∃ n : ℕ, (2:ℝ)^n ≤ s ∧ log s ≤ (n:ℝ)+1 := by
  have h₂ : 0 < log 2 := Real.log_pos (by norm_num)
  have h₀ : 0 ≤ log s/log 2 := div_nonneg (Real.log_nonneg hs) h₂.le
  let n := ⌊log s/log 2⌋₊
  have h₁ : (n:ℝ) ≤ log s/log 2 := Nat.floor_le h₀
  have h₃ : log s/log 2 < (n:ℝ)+1 := Nat.lt_floor_add_one _
  refine ⟨n,?_,?_⟩
  · rw [← Real.log_le_log_iff (by positivity) (by linarith : 0 < s),Real.log_pow]
    exact (le_div_iff₀ h₂).mp h₁
  refine ((div_lt_iff₀ h₂).mp h₃).le.trans ?_
  exact mul_le_of_le_one_right (by positivity)
    (by linarith [Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)])

lemma absorb {n : ℕ} (hs : 1 ≤ s) (hn : (2:ℝ)^n ≤ s) :
    2*exp (-4*s^2) ≤ exp (-2*(s*2^n)) := by
  have hs' : 0 ≤ s := by linarith
  have h₂ : (2:ℝ) ≤ exp 1 := by linarith [Real.add_one_le_exp 1]
  refine (mul_le_mul_of_nonneg_right h₂ (exp_pos _).le).trans ?_
  rw [← Real.exp_add,Real.exp_le_exp]
  nlinarith [mul_le_mul_of_nonneg_left hn hs']

lemma log_upper {n : ℕ} (hs : 1 ≤ s) (hn : log s ≤ (n:ℝ)+1) :
    log (4*s^2) ≤ 2*(n:ℝ)+4 := by
  rw [show (4:ℝ) = 2^2 by norm_num,
    Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow]
  push_cast
  linarith [Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)]

/-- A single explicit ordinary finite minorant suffices. Uniformity is
with respect to the first-moment bound R. -/
theorem finite_rate (hm : TraceSupport.Arithmetic μ) (hi : TraceGood.finiteLog μ)
    (hR : mean μ ≤ R) {A : Finset P} {a : P → ℝ} {b : ℝ}
    (ho : TraceArcsine.Ordinary A a b) (ha : ∀ p ∈ A, 0 < a p)
    (hd : ∀ p ∈ A, 0 < p.natDegree) (hsep : Separated A)
    (hδ : 0 < δ) (hsmall : δ ≤ δ₀) (hgap : mean μ - b ≤ 2*δ) :
    energy μ ≤ constant R / log (log (1/δ)) := by
  have hR₀ : 0 ≤ R := (mean_nn hm).trans hR
  have hconst := four_le hR₀
  have hpos := loglog_pos hδ hsmall
  by_cases he : 0 ≤ energy μ
  · rw [le_div_iff₀ hpos]
    obtain ⟨s,hs₀,hδ',hlog⟩ := choose_scale hδ hsmall
    have hs := threshold.trans hs₀
    have hs₁ : 1 ≤ s := by linarith
    have hc : TraceSupport.C ≤ s := (le_max_right _ _).trans hs₀
    rw [hlog]
    by_cases hE : 1 ≤ s*energy μ
    · obtain ⟨n,hn,hln⟩ := choose_count hs₁
      have he' : err μ b ≤ exp (-2*(s*2^n)) := hgap.trans (by rw [hδ']; exact absorb hs₁ hn)
      obtain ⟨h₁,h₂,hg⟩ := TraceGood.good hi
      have ht := TraceOsc.quantitative hm hg (TraceGood.K_pos μ).le he
        (TraceClosure.energy_input hm hi) ho ha hd hsep hs hc hE n he'
      have hu := uniform_bound hm hi he hR hg
      have h₀ : 0 ≤ TraceOsc.bound (TraceGood.part μ) (TraceGood.K μ) :=
        (TraceGood.K_pos μ).le.trans (TraceOsc.bound_ge _ _)
      have hmax : energy μ ≤ 2*R := by linarith [loss_le hm hi,TraceGood.total_nn μ]
      have hw : (n:ℝ)*energy μ ≤ 5760*uniform R*(cost+2*R) := by
        refine ht.trans (mul_le_mul (mul_le_mul_of_nonneg_left hu (by norm_num))
          (add_le_add le_rfl hmax) (add_nonneg cost_pos he)
          (mul_nonneg (by norm_num) (uniform_nn hR₀)))
      have h₃ := mul_le_mul_of_nonneg_left (log_upper hs₁ hln) he
      unfold constant
      linarith
    have h₁ : log (4*s^2) ≤ 4*s := by
      rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow]
      push_cast
      linarith [Real.log_le_sub_one_of_pos (show (0:ℝ) < 4 by norm_num),
        Real.log_le_sub_one_of_pos (show 0 < s by linarith)]
    linarith [mul_le_mul_of_nonneg_left h₁ he]
  exact (le_of_not_ge he).trans (div_nonneg (by linarith) hpos.le)

/-- Double-logarithmic bound under the existence of normalized ordinary
duals approaching L. The number L need not be assumed optimal. -/
theorem near_minimum (h : SharpAt L)
    (hm : TraceSupport.Arithmetic μ) (hi : TraceGood.finiteLog μ)
    (hδ : 0 < δ) (hsmall : δ ≤ δ₀) (hnear : mean μ ≤ L+δ) :
    energy μ ≤ constant (L+1) / log (log (1/δ)) := by
  obtain ⟨A,a,b,ho,ha,hd,hs,hb⟩ := h δ hδ
  exact finite_rate hm hi (hnear.trans (add_le_add le_rfl (hsmall.trans small_le)))
    ho ha hd hs hδ hsmall (by linarith)

/-- Explicit uniform constants. The class quantified over is exactly the
nonatomic real probabilities satisfying Arithmetic and finiteLog. -/
theorem uniform_rate (h : SharpAt L) :
    ∃ C δ₁ : ℝ, 0 < C ∧ 0 < δ₁ ∧
      ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν] [NullSingletonClass ν],
      TraceSupport.Arithmetic ν → TraceGood.finiteLog ν →
      ∀ ε : ℝ, 0 < ε → ε ≤ δ₁ → mean ν ≤ L+ε →
        energy ν ≤ C / log (log (1/ε)) := by
  refine ⟨max 1 (constant (L+1)),δ₀,lt_of_lt_of_le zero_lt_one (le_max_left _ _),
    small_pos,?_⟩
  intro ν _ _ hm hi ε hε hs hn
  exact (near_minimum h hm hi hε hs hn).trans
    (div_le_div_of_nonneg_right (le_max_right _ _) (loglog_pos hε hs).le)

#print axioms loss_le
#print axioms finite_rate
#print axioms near_minimum
#print axioms uniform_rate
end TraceRate
end

