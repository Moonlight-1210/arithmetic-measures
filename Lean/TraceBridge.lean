import TraceSupport

/-!
Circle-energy estimates for the deleted and retained parts of a finite dual.
All averages against the input probability are Bochner integrals. The only
unproved potential-theoretic input in the energy estimates is the explicitly
stated conditional negative definiteness inequality (Negative).
-/
noncomputable section
open MeasureTheory Real Filter TraceRoots TracePoisson TraceMajorant TraceArcsine
open TraceSupport
open scoped Classical
namespace TraceBridge

variable {A B : Finset P} {a w : P → ℝ} {b y E s : ℝ}
variable {μ : Measure ℝ} [IsProbabilityMeasure μ] [NullSingletonClass μ]

def mass (B : Finset P) (w : P → ℝ) : ℝ := ∑ p ∈ B, w p * p.natDegree

def average (μ : Measure ℝ) (p : P) (y : ℝ) : ℝ :=
  ∫ x : ℝ, truncated p x y ∂μ

def mixed (μ : Measure ℝ) (B : Finset P) (w Y : P → ℝ) : ℝ :=
  ∑ p ∈ B, w p * average μ p (Y p)

def slack (A : Finset P) (a : P → ℝ) (b x : ℝ) := x - dual A a b x

def err (μ : Measure ℝ) (b : ℝ) := (∫ x : ℝ, x ∂μ) - b

def Separated (A : Finset P) : Prop :=
  ∀ p ∈ A, ∀ q ∈ A, p ≠ q → Disjoint (rootsOf p) (rootsOf q)

/-- The inequality I(Mμ−σ) ≤ 0, written for E = I(μ), the circle
potential log max(distance,r) and radii r_p = (Y p)^2. -/
def Negative (μ : Measure ℝ) (E : ℝ) (B : Finset P) (w Y : P → ℝ) : Prop :=
  E * (mass B w)^2 -
    2 * mass B w * (mixed μ B w Y - ∑ p ∈ B, w p * logLead p) +
    (∑ p ∈ B, ∑ q ∈ B, w p * w q *
      pairBlock (rootsOf p) (rootsOf q) ((Y p)^2) ((Y q)^2)) ≤ 0

omit [NullSingletonClass μ] in
lemma slack_sub (hm : Arithmetic μ) (ho : Ordinary A a b) (hb : B ⊆ A) :
    Integrable (fun x : ℝ => x - dual B a b x) μ ∧
      (∫ x : ℝ, x - dual B a b x ∂μ) ≤ (∫ x : ℝ, x ∂μ) - b := by
  let f (p : P) (x : ℝ) := a p * log ‖Polynomial.aeval (x:ℂ) p‖
  have hf (p : P) (hp : p ∈ B) : Integrable (f p) μ :=
    (hm.finite p (ho.nonzero p (hb hp))).const_mul (a p)
  have hs := integrable_finsetSum B hf
  have hu : Integrable (fun x => b + ∑ p ∈ B, f p x) μ := (integrable_const (μ:=μ) b).add hs
  refine ⟨hm.first.sub hu,?_⟩
  change (∫ x : ℝ, x - (b + ∑ p ∈ B, f p x) ∂μ) ≤ _
  rw [integral_sub hm.first hu,integral_add (integrable_const b) hs,integral_const,
    integral_finsetSum B hf]
  simp only [probReal_univ,one_smul]
  apply sub_le_sub_left
  apply le_add_of_nonneg_right
  apply Finset.sum_nonneg
  intro p hp
  unfold f
  rw [integral_const_mul]
  exact mul_nonneg (ho.nonneg p (hb hp)) (hm.lower p (ho.nonzero p (hb hp)))


omit [NullSingletonClass μ] in
lemma cut_integrable (hm : Arithmetic μ) (p : P) (hy : 0 < y) :
    Integrable (fun x : ℝ => truncated p x y) μ := by
  have ht (z : ℂ) : Integrable (fun x : ℝ => log (max (y^2) ‖(x:ℂ)-z‖)) μ := by
    have hc : Continuous (fun x : ℝ => log (max (y^2) ‖(x:ℂ)-z‖)) := by
      fun_prop (disch := intro; positivity)
    have hh : Integrable (fun x : ℝ => |x| + (‖z‖ + y^2 + |log (y^2)|)) μ :=
      hm.first.abs.add (integrable_const _)
    refine hh.mono' hc.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
    have hl := Real.log_le_log (show 0 < y^2 by positivity)
      (le_max_left _ ‖(x:ℂ)-z‖)
    have hu := Real.log_le_self (show 0 ≤ max (y^2) ‖(x:ℂ)-z‖ by positivity)
    have h := norm_sub_le (x:ℂ) z
    rw [Complex.norm_real,Real.norm_eq_abs] at h
    have hu' : max (y^2) ‖(x:ℂ)-z‖ ≤ |x| + ‖z‖ + y^2 :=
      max_le (by linarith [abs_nonneg x,norm_nonneg z]) (by linarith [sq_nonneg y])
    rw [Real.norm_eq_abs]
    exact abs_le.mpr ⟨by linarith [neg_abs_le (log (y^2)),abs_nonneg x,norm_nonneg z,sq_nonneg y],by linarith [abs_nonneg (log (y^2))]⟩
  exact (integrable_const (μ:=μ) (logLead p)).add (integrable_finsetSum (rootsOf p)
    (f:=fun z (x : ℝ) => log (max (y^2) ‖(x:ℂ)-z‖)) fun z _ => ht z)

lemma partial_cut (ho : Ordinary A a b) (hb : B ⊆ A) (hy : 0 < y)
    (x : ℝ) (hx : 0 ≤ x) (hr : regular A x) :
    ∑ p ∈ B, a p * truncated p x y ≤ slack (A \ B) a b x + C*y := by
  have hu : b + (∑ p ∈ A, a p * truncated p x y) ≤ x+C*y :=
    pointwise (major ho) x y hx hy
  have hl : (∑ p ∈ A \ B, a p * log ‖Polynomial.aeval (x:ℂ) p‖) ≤
      ∑ p ∈ A \ B, a p * truncated p x y := by
    apply Finset.sum_le_sum
    intro p hp
    have hi := Finset.sdiff_subset hp
    have hl' := regularValue_le p (ho.nonzero p hi) (ho.simple p hi) x y hy
    rw [regularValue, if_neg (hr p hi)] at hl'
    exact mul_le_mul_of_nonneg_left hl' (ho.nonneg p hi)
  rw [← Finset.sum_sdiff hb] at hu
  unfold slack dual
  linarith

/-- Integrated truncated contribution of an arbitrary subfamily. The complement
is bounded from below by ordinary evaluations and arithmeticity. -/
lemma mixed_le (hm : Arithmetic μ) (ho : Ordinary A a b) (hb : B ⊆ A) (hy : 0 < y) :
    mixed μ B a (fun _ => y) ≤ err μ b + C*y := by
  let f (p : P) (x : ℝ) := a p * truncated p x y
  have hf (p : P) (_hp : p ∈ B) : Integrable (f p) μ :=
    (cut_integrable hm p hy).const_mul (a p)
  obtain ⟨hs,hu⟩ := slack_sub hm ho (show A \ B ⊆ A from Finset.sdiff_subset)
  have h₁ : Integrable (fun x => slack (A \ B) a b x + C*y) μ :=
    hs.add (integrable_const _)
  have hi : (fun x => ∑ p ∈ B, f p x) ≤ᵐ[μ] (fun x => slack (A \ B) a b x + C*y) := by
    filter_upwards [hm.nonnegative,ae_regular ho] with x hx hr
    exact partial_cut ho hb hy x hx hr
  have h₂ := integral_mono_ae (integrable_finsetSum B hf) h₁ hi
  unfold slack at h₂
  rw [integral_finsetSum B hf,integral_add hs (integrable_const (C*y)),integral_const,
    probReal_univ,one_smul] at h₂
  unfold f at h₂
  simp_rw [integral_const_mul] at h₂
  exact h₂.trans (add_le_add hu le_rfl)

lemma single_le (hm : Arithmetic μ) (ho : Ordinary A a b) {p : P}
    (hp : p ∈ A) (hy : 0 < y) :
    a p * average μ p y ≤ err μ b + C*y := by
  simpa only [mixed,Finset.sum_singleton] using
    mixed_le hm ho (Finset.singleton_subset_iff.mpr hp) hy

/-- Truncated polynomial logarithms are bounded below by their degrees
times the log radius. -/
lemma cut_lower (ho : Ordinary A a b) (hb : B ⊆ A) (x : ℝ) (hy : 0 < y) :
    mass B a * (2*log y) ≤ ∑ p ∈ B, a p * truncated p x y := by
  unfold mass
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro p hp
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (ho.nonneg p (hb hp))
  have h := Finset.sum_le_sum (s:=rootsOf p) (fun z _ =>
    Real.log_le_log (show 0 < y^2 by positivity) (le_max_left _ ‖(x:ℂ)-z‖))
  rw [Finset.sum_const,nsmul_eq_mul,count_roots (ho.simple p (hb hp)),Real.log_pow] at h
  norm_num at h
  exact h.trans (le_add_of_nonneg_left (lead_nonneg (ho.nonzero p (hb hp))))

/-- Direct version of (13)-(14) via lower control on the retained slack. -/
theorem tail_L1 (hm : Arithmetic μ) (ho : Ordinary A a b) (hb : B ⊆ A) (hs₀ : 0 ≤ s) :
    (∫ x : ℝ, |slack (A \ B) a b x| ∂μ) ≤
      err μ b + (4*s*mass B a + 2*C*exp (-s)) := by
  obtain ⟨hs,hu⟩ := slack_sub hm ho (show A \ B ⊆ A from Finset.sdiff_subset)
  let d := 4*s*mass B a + 2*C*exp (-s)
  have hh : Integrable (slack (A \ B) a b) μ := hs
  have h₁ : Integrable (fun x => slack (A \ B) a b x + d) μ := hh.add (integrable_const _)
  have hj : (fun x => |slack (A \ B) a b x|) ≤ᵐ[μ] (fun x => slack (A \ B) a b x + d) := by
    filter_upwards [hm.nonnegative,ae_regular ho] with x hx hr
    have ht := (cut_lower ho hb x (exp_pos (-s))).trans (partial_cut ho hb (exp_pos _) x hx hr)
    rw [Real.log_exp] at ht
    have hnn : 0 ≤ mass B a := Finset.sum_nonneg fun p hp =>
      mul_nonneg (ho.nonneg p (hb hp)) (Nat.cast_nonneg _)
    have hd : 0 ≤ d := by unfold d; have := C_nn; positivity
    apply abs_le.mpr
    unfold d at *
    constructor <;> linarith
  have h₂ := integral_mono_ae hh.abs h₁ hj
  rw [integral_add hh (integrable_const d),integral_const,probReal_univ,one_smul] at h₂
  exact h₂.trans (add_le_add hu le_rfl)

omit [IsProbabilityMeasure μ] [NullSingletonClass μ] in
lemma circle_bound (ho : Ordinary A a b) (hs : Separated A) (hb : B ⊆ A)
    (hw : ∀ p ∈ B, 0 ≤ w p) {Y : P → ℝ} (hy : ∀ p ∈ B, 0 < Y p)
    (hneg : Negative μ E B w Y) :
    E * (mass B w)^2 ≤ 2*mass B w*mixed μ B w Y +
      (∑ p ∈ B, (w p)^2 * (p.natDegree:ℝ) * log (1/(Y p)^2)) := by
  have hh := algebraic_circle_energy B w (fun p => (Y p)^2)
    (fun p hp => pow_pos (hy p hp) _) hw (fun p hp => ho.nonzero p (hb hp))
    (fun p hp => ho.simple p (hb hp)) (fun p hp q hq => hs p (hb hp) q (hb hq))
  unfold Negative mass at hneg
  unfold mass
  linarith

omit [IsProbabilityMeasure μ] [NullSingletonClass μ] in
lemma circle_cost (ho : Ordinary A a b) (hs : Separated A) (hb : B ⊆ A)
    (hw : ∀ p ∈ B, 0 ≤ w p) {Y : P → ℝ} (hy : ∀ p ∈ B, 0 < Y p)
    (hneg : Negative μ E B w Y) {U V : ℝ} (hu : mixed μ B w Y ≤ U)
    (hv : (∑ p ∈ B, (w p)^2 * (p.natDegree:ℝ) * log (1/(Y p)^2)) ≤ V * mass B w)
    (hn : 0 ≤ 2*U + V) :
    mass B w * E ≤ 2*U + V := by
  have hh := circle_bound ho hs hb hw hy hneg
  have hm : 0 ≤ mass B w := Finset.sum_nonneg fun p hp =>
    mul_nonneg (hw p hp) (Nat.cast_nonneg _)
  rcases hm.eq_or_lt with h|h
  · rw [← h,zero_mul]
    exact hn
  apply le_of_mul_le_mul_left _ h
  linarith [mul_le_mul_of_nonneg_left hu (show 0 ≤ 2*mass B w by positivity)]

/-- Estimate (12), with the sharper error from the integrated truncation. -/
theorem tail_energy (hm : Arithmetic μ) (ho : Ordinary A a b) (hs : Separated A)
    (hb : B ⊆ A) (hs₀ : 0 ≤ s) (hsmall : ∀ p ∈ B, a p ≤ exp (-s))
    (hneg : Negative μ E B a (fun _ => exp (-s))) :
    mass B a * E ≤ 2*(C+s)*exp (-s) + 2*err μ b := by
  have h₀ : 0 ≤ err μ b := by
    obtain ⟨hf,hu⟩ := integrated_slack hm ho
    refine le_trans (integral_nonneg_of_ae ?_) hu
    filter_upwards [hm.nonnegative,ae_regular ho] with x hx hr
    exact sub_nonneg.mpr (closed_linear ho x hx hr)
  have hV : (∑ p ∈ B, (a p)^2 * (p.natDegree:ℝ) * log (1/(exp (-s))^2)) ≤
      (2*s*exp (-s)) * mass B a := by
    unfold mass
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro p hp
    rw [one_div,Real.log_inv,Real.log_pow,Real.log_exp]
    have hh := mul_le_mul_of_nonneg_right (hsmall p hp)
      (show 0 ≤ 2*s*a p*(p.natDegree:ℝ) by have := ho.nonneg p (hb hp); positivity)
    norm_num
    linarith
  have hnn : 0 ≤ 2*(err μ b + C*exp (-s)) + 2*s*exp (-s) := by
    have := C_nn
    positivity
  have ht := circle_cost ho hs hb (fun p hp => ho.nonneg p (hb hp))
    (fun _ _ => exp_pos (-s)) hneg (mixed_le hm ho hb (exp_pos _)) hV hnn
  linarith

def t (a : P → ℝ) (p : P) : ℝ := log⁺ (1/a p)
def Y (a : P → ℝ) (p : P) : ℝ := exp (-2*t a p - 1)
def W (a : P → ℝ) (p : P) : ℝ := 1/(4*t a p + 2)

lemma t_nonneg (a : P → ℝ) (p : P) : 0 ≤ t a p := Real.posLog_nonneg

lemma t_scale {p : P} (hp : 0 < a p) : exp (-(t a p)) ≤ a p := by
  unfold t
  rw [Real.posLog_eq_log_max_one (by positivity),Real.exp_neg,
    Real.exp_log (by positivity)]
  have he : 1/a p ≤ max 1 (1/a p) := le_max_right _ _
  have hi := one_div_le_one_div_of_le (one_div_pos.mpr hp) he
  simpa [one_div] using hi

lemma Y_bound {p : P} (hp : 0 < a p) : Y a p ≤ (a p)^2 := by
  have hu := pow_le_pow_left₀ (exp_pos _).le (t_scale hp) 2
  rw [sq,← Real.exp_add] at hu
  exact (Real.exp_le_exp.mpr (by linarith : -2*t a p - 1 ≤ -t a p + -t a p)).trans hu

lemma W_bounds (a : P → ℝ) (p : P) : 0 < W a p ∧ W a p ≤ 1 := by
  have hn := t_nonneg a p
  have hp : 0 < 4*t a p+2 := by linarith
  exact ⟨one_div_pos.mpr hp,(div_le_one hp).mpr (by linarith)⟩

lemma W_cancel (a : P → ℝ) (p : P) :
    (W a p)^2 * (p.natDegree:ℝ) * log (1/(Y a p)^2) = W a p * p.natDegree := by
  have hn := t_nonneg a p
  have hp : 0 < 4*t a p+2 := by linarith
  unfold W Y
  rw [one_div,Real.log_div one_ne_zero (by positivity),Real.log_one,Real.log_pow,Real.log_exp]
  push_cast
  field_simp
  ring

lemma weighted_mixed (hm : Arithmetic μ) (ho : Ordinary A a b) (hb : B ⊆ A)
    (hd : ∀ p ∈ B, 0 < p.natDegree) (ha : ∀ p ∈ B, 0 < a p)
    (he : ∀ p ∈ B, err μ b ≤ (a p)^2) :
    mixed μ B (W a) (Y a) ≤ (1+C)*(8/log 2) := by
  have h₀ : 0 ≤ 1+C := by linarith [C_nn]
  have h₁ (p : P) (hp : p ∈ B) :
      W a p * average μ p (Y a p) ≤ (1+C)*(p.natDegree*a p) := by
    have hpos := ha p hp
    have hdeg : (1:ℝ) ≤ p.natDegree := by exact_mod_cast hd p hp
    have hcut := single_le hm ho (hb hp) (show 0 < Y a p from exp_pos _)
    have hc := mul_le_mul_of_nonneg_left (Y_bound hpos) C_nn
    have hu : average μ p (Y a p) ≤ (1+C)*a p := by
      apply le_of_mul_le_mul_left _ hpos
      linarith [he p hp]
    have hw := W_bounds a p
    calc
      _ ≤ W a p * ((1+C)*a p) := mul_le_mul_of_nonneg_left hu hw.1.le
      _ ≤ (1+C)*a p := mul_le_of_le_one_left (by positivity) hw.2
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hpos.le hdeg) h₀
  have h₂ : ∑ p ∈ B, (p.natDegree:ℝ)*a p ≤ 8/log 2 :=
    (Finset.sum_le_sum_of_subset_of_nonneg hb fun p hp _ =>
      mul_nonneg (Nat.cast_nonneg _) (ho.nonneg p hp)).trans (degree_bound ho)
  have hu := Finset.sum_le_sum h₁
  rw [← Finset.mul_sum] at hu
  exact hu.trans (mul_le_mul_of_nonneg_left h₂ h₀)

/-- Estimate (15), using the actual degree and the coefficient of each
polynomial. This holds for any retained family with a uniform error budget. -/
theorem retained_energy (hm : Arithmetic μ) (ho : Ordinary A a b) (hs : Separated A)
    (hb : B ⊆ A) (hd : ∀ p ∈ B, 0 < p.natDegree) (ha : ∀ p ∈ B, 0 < a p)
    (he : ∀ p ∈ B, err μ b ≤ (a p)^2)
    (hneg : Negative μ E B (W a) (Y a)) :
    (∑ p ∈ B, (p.natDegree:ℝ)/(4*t a p+2)) * E ≤ 2*((1+C)*(8/log 2))+1 := by
  have hu := weighted_mixed hm ho hb hd ha he
  have hv : (∑ p ∈ B, (W a p)^2 * (p.natDegree:ℝ) * log (1/(Y a p)^2)) ≤
      1 * mass B (W a) := by
    rw [one_mul]
    exact le_of_eq (Finset.sum_congr rfl fun p _ => W_cancel a p)
  have hnn : 0 ≤ 2*((1+C)*(8/log 2))+1 := by have := C_nn; positivity
  have hh := circle_cost ho hs hb (fun p _ => (W_bounds a p).1.le)
    (fun _ _ => exp_pos _) hneg hu hv hnn
  convert hh using 2
  apply Finset.sum_congr rfl
  intro p _
  unfold W
  ring

#print axioms tail_energy
#print axioms tail_L1
#print axioms retained_energy
#print axioms mixed_le
end TraceBridge
end

