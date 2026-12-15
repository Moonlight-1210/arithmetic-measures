import RadialRefund

/-! Single logarithmic bounds on an exponentially small error scale. -/
noncomputable section
open Real
namespace RadialWindow

def start (C δ₀ : ℝ) : ℝ :=
  max 16 (max ((2*log (C+3))^2) ((log (C+3)-log δ₀)^2))

theorem window {C δ₀ : ℝ} (hc : 0 ≤ C) (h₀ : 0 < δ₀) :
    ∃ D : ℝ, 4 ≤ D ∧ ∀ d : ℝ, D ≤ d →
      (C+3)*exp (-sqrt d) ≤ δ₀ ∧
      log d / 4 ≤ log (log (1 / ((C+3)*exp (-sqrt d)))) := by
  refine ⟨start C δ₀, (show (4:ℝ) ≤ 16 by norm_num).trans (le_max_left _ _),?_⟩
  intro d hd
  obtain ⟨hd₁,hd₂,hd₃⟩ := show 16 ≤ d ∧ (2*log (C+3))^2 ≤ d ∧
      (log (C+3)-log δ₀)^2 ≤ d from
    ⟨(le_max_left _ _).trans hd,(le_max_left _ _).trans ((le_max_right _ _).trans hd),
      (le_max_right _ _).trans ((le_max_right _ _).trans hd)⟩
  have hp : 0 < d := by linarith
  have hp' : 0 < C+3 := by linarith
  have ht : 2*log (C+3) ≤ sqrt d :=
    le_of_sq_le_sq (by rw [sq_sqrt hp.le]; exact hd₂) (sqrt_nonneg _)
  have hs : log (C+3) - log δ₀ ≤ sqrt d :=
    le_of_sq_le_sq (by rw [sq_sqrt hp.le]; exact hd₃) (sqrt_nonneg _)
  have he : log ((C+3) * exp (-sqrt d)) = log (C+3) - sqrt d := by
    rw [log_mul hp'.ne' (exp_pos _).ne',log_exp,sub_eq_add_neg]
  constructor
  · rw [← log_le_log_iff (by positivity) h₀,he]
    linarith
  rw [one_div,log_inv,he]
  have h₂ : (2:ℝ)^4 ≤ d := by norm_num; exact hd₁
  have hl := log_le_log (by positivity) h₂
  rw [log_pow,Nat.cast_ofNat] at hl
  have hk : log (sqrt d / 2) ≤ log (-(log (C+3) - sqrt d)) :=
    log_le_log (by positivity) (by linarith)
  rw [log_div (by positivity) (by norm_num),log_sqrt hp.le] at hk
  linarith

theorem rate {A d δ : ℝ} (ha : 0 ≤ A) (hd : 4 ≤ d)
    (hl : log d / 4 ≤ log (log (1/δ))) :
    A / log (log (1/δ)) ≤ 4*A / log d := by
  have hp : 0 < log d := log_pos (by linarith)
  have hp' : 0 < log (log (1/δ)) := by linarith
  rw [div_le_div_iff₀ hp' hp]
  linarith [mul_le_mul_of_nonneg_left hl ha]

#print axioms window
#print axioms rate
end RadialWindow
