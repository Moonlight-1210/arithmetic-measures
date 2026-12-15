import ChebAnchor
import ChebFactors

/-!
The derivative of a real polynomially weighted integer log product
is represented by a real rational function, with its complex partial
fractions indexed by tagged roots of the original factors.
-/
noncomputable section
open Real Polynomial TraceRoots TraceMajorant TraceChain TraceCover
open scoped Classical
namespace ChebSlope

def rem (A : Finset P) (a : P → ℝ) (b : ℝ) (F : ℝ[X]) (x : ℝ) :=
  ChebFactors.field A a x - (b + F.eval x)

def ext (F : ℝ[X]) := (Polynomial.derivative F).map (algebraMap ℝ ℂ)

variable {A : Finset P}

lemma points_card (hs : ∀ p ∈ A, (p.aroots ℂ).Nodup) :
    (TraceOsc.points A).card = TraceChain.D A := by
  rw [TraceOsc.points,Finset.card_sigma]
  exact Finset.sum_congr rfl fun p hp => count_roots (hs p hp)

lemma ext_degree (F : ℝ[X]) : (ext F).natDegree = (derivative F).natDegree :=
  natDegree_map_eq_of_injective (FaithfulSMul.algebraMap_injective ℝ ℂ) _

lemma ext_eval (F : ℝ[X]) (x : ℝ) :
    (ext F).eval (x:ℂ) = (((derivative F).eval x:ℝ):ℂ) := by
  change (ext F).eval (algebraMap ℝ ℂ x) = algebraMap ℝ ℂ ((derivative F).eval x)
  rw [ext,eval_map,eval₂_at_apply]

lemma actual (a : P → ℝ) (b : ℝ) (F : ℝ[X])
    (hs : ∀ p ∈ A, (p.aroots ℂ).Nodup) (x : ℝ) (hr : regular A x) :
    ((deriv (rem A a b F) x : ℝ) : ℂ) =
      ChebAnchor.slope (TraceOsc.points A) (fun i => i.2) (fun i => a i.1) (ext F) x := by
  have hd := (ChebFactors.diff a hr).hasDerivAt
  have hh := ((hasDerivAt_id' x).fun_sub hd).deriv
  have ht := TraceOsc.actual a 0 x hr
  have he : TraceBridge.slack A a 0 = fun t => t - ChebFactors.field A a t := by
    ext t
    simp [TraceBridge.slack,dual,ChebFactors.field]
  rw [he,hh,Complex.ofReal_sub,Complex.ofReal_one,TraceOsc.G] at ht
  have hf := sub_right_inj.mp ht
  have hrem := (hd.fun_sub ((F.hasDerivAt x).const_add b)).deriv
  unfold rem
  rw [hrem,Complex.ofReal_sub,hf,ChebAnchor.slope,ext_eval,TraceOsc.points,Finset.sum_sigma]
  congr 1
  exact Finset.sum_congr rfl fun p hp => by
    rw [TraceOsc.log_deriv_eq p x (hr p hp) (hs p hp),Finset.mul_sum]
    simp only [div_eq_mul_inv]

theorem rational (a : P → ℝ) (b : ℝ) (F : ℝ[X])
    (hn : ∀ p ∈ A, p ≠ 0) (hs : ∀ p ∈ A, (p.aroots ℂ).Nodup) :
    ∃ p q : ℝ[X], q ≠ 0 ∧ p.natDegree ≤ D A + (ext F).natDegree ∧
      q.natDegree ≤ D A + (ext F).natDegree ∧
      (∀ x : ℝ, q.eval x ≠ 0 → HasDerivAt (rem A a b F) (ratio p q x) x) ∧
      ∀ x : ℝ, q.eval x ≠ 0 → regular A x → ((ratio p q x : ℝ):ℂ) =
        ChebAnchor.slope (TraceOsc.points A) (fun i => i.2) (fun i => a i.1) (ext F) x := by
  obtain ⟨p,q,hd,hD,h⟩ := TraceChain.proper A a hn
  have hq : q ≠ 0 := degree_ne_bot.mp (ne_bot_of_gt hd)
  have hp : p.natDegree ≤ D A := (natDegree_le_of_degree_le (hd.le.trans (degree_le_natDegree))).trans hD
  have he (x : ℝ) (hx : q.eval x ≠ 0) :
      HasDerivAt (rem A a b F) (ratio (p - q * derivative F) q x) x := by
    have hf : HasDerivAt (ChebFactors.field A a) (p.eval x/q.eval x) x := by
      unfold ChebFactors.field
      simp_rw [real_aeval]
      exact h x hx
    have hr : ratio (p - q * derivative F) q x =
        p.eval x/q.eval x - (derivative F).eval x := by
      rw [ratio,eval_sub,eval_mul,sub_div,mul_div_cancel_left₀ _ hx]
    rw [hr]
    exact hf.fun_sub ((F.hasDerivAt x).const_add b)
  refine ⟨p - q * derivative F,q,hq,?_,hD.trans (Nat.le_add_right _ _),he,?_⟩
  · rw [ext_degree]
    exact (natDegree_sub_le _ _).trans (max_le (hp.trans (Nat.le_add_right _ _))
      (natDegree_mul_le.trans (Nat.add_le_add_right hD _)))
  intro x hx hr
  rw [← (he x hx).deriv]
  exact actual a b F hs x hr

#print axioms points_card
#print axioms actual
#print axioms rational
end ChebSlope

