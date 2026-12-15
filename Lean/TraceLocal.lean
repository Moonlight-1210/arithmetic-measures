import TraceNormalize

/-!
Local finite duals suffice. Arcsine averaging samples only [0,8].
The resulting height and degree estimates give a pointwise upper bound
on the whole half-line, strong enough past TraceTail.cutoff.

No inequality at a zero of a logarithm is used. Passing from raw input
to normalized factors may change the list and the weights, while
preserving the lower bound b.
-/
noncomputable section
open Real Filter Metric TraceRoots TraceMajorant TraceMajorant.Avg
open TraceArcsine TraceTail
open scoped Classical
namespace TraceNormalize

variable {A : Finset P} {u : P → ℝ} {b : ℝ}

structure OnWindow (A : Finset P) (u : P → ℝ) (b : ℝ) : Prop where
  nonzero : ∀ p ∈ A, p ≠ 0
  simple : ∀ p ∈ A, (p.aroots ℂ).Nodup
  nonneg : ∀ p ∈ A, 0 ≤ u p
  base : 0 ≤ b
  linear : ∀ x ∈ Set.Icc (0:ℝ) 8, regular A x → dual A u b x ≤ x

namespace OnWindow

lemma budget (h : OnWindow A u b) : b + ∑ p ∈ A, u p * polyJ p ≤ 8 := by
  have hg : Avg (fun v => b + ∑ p ∈ A, u p * polyG p v) (b + ∑ p ∈ A, u p * polyJ p) :=
    (Avg.const b).add (Avg.sum (F:=fun p v => u p * polyG p v) _ fun p _ =>
      (avg_polyG p).scale (u p))
  apply hg.le (Avg.const 8)
  have he : ∀ᶠ v in onCircle, ∀ p ∈ A, Polynomial.aeval (arc v:ℂ) p ≠ 0 ∧
      polyG p v = log ‖Polynomial.aeval (arc v:ℂ) p‖ :=
    (eventually_all_finset A).mpr fun p hi => ae_polyG p (h.nonzero p hi) (h.simple p hi)
  filter_upwards [he, self_mem_codiscreteWithin (sphere (0:ℂ) |(1:ℝ)|)] with v hv hn
  have hv' : ‖v‖ = 1 := by simpa [mem_sphere_iff_norm] using hn
  have hb := abs_le.mp ((Complex.abs_re_le_norm v).trans hv'.le)
  have hw : arc v ∈ Set.Icc (0:ℝ) 8 := by constructor <;> unfold arc <;> linarith
  rw [Finset.sum_congr rfl (fun p hi => congrArg (u p * ·) (hv p hi).2)]
  exact (h.linear _ hw (fun p hi => (hv p hi).1)).trans hw.2

lemma degree_bound (h : OnWindow A u b) :
    ∑ p ∈ A, (p.natDegree:ℝ)*u p ≤ 8/log 2 := by
  rw [le_div_iff₀ (Real.log_pos (by norm_num)),Finset.sum_mul]
  refine le_trans ?_ (show ∑ p ∈ A, u p * polyJ p ≤ 8 by linarith [h.budget,h.base])
  refine Finset.sum_le_sum fun p hp => ?_
  have hlow : ∑ _z ∈ rootsOf p, log 2 ≤ ∑ z ∈ rootsOf p, J z := by
    refine Finset.sum_le_sum fun z _ => ?_
    unfold J
    exact (le_add_of_nonneg_right posLog_nonneg).trans (le_add_of_nonneg_right posLog_nonneg)
  rw [Finset.sum_const,nsmul_eq_mul,count_roots (h.simple p hp)] at hlow
  have he : (p.natDegree:ℝ)*log 2 ≤ polyJ p :=
    hlow.trans (le_add_of_nonneg_left (lead_nonneg (h.nonzero p hp)))
  rw [mul_right_comm, mul_comm _ (u p)]
  exact mul_le_mul_of_nonneg_left he (h.nonneg p hp)

lemma growth (h : OnWindow A u b) (x : ℝ) (hx : 0 ≤ x) (hr : regular A x) :
    dual A u b x ≤ M₀*(1+log (1+x)) := by
  have h₀ : 0 < log 2 := log_pos (by norm_num)
  have h₁ := log_nonneg (show 1 ≤ 1+x by linarith)
  have h₂ : 0 < 8/log 2 := by positivity
  have h₃ := mul_le_mul_of_nonneg_right h.degree_bound h₁
  have hh (p : P) (hi : p ∈ A) :
      u p * log ‖Polynomial.aeval (x:ℂ) p‖ ≤
        ((p.natDegree:ℝ)*u p)*log (1+x) + 3*(u p*polyJ p) := by
    have hb := logP_upper (h.nonzero p hi) (h.simple p hi) x hx (hr p hi)
    linarith [mul_le_mul_of_nonneg_left hb (h.nonneg p hi)]
  have hu := Finset.sum_le_sum hh
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum] at hu
  unfold dual M₀
  linarith [h.budget,h.base]

lemma far (h : OnWindow A u b) {x : ℝ} (hx : cutoff < x) (hr : regular A x) :
    dual A u b x ≤ x/2 :=
  (h.growth _ (cutoff_pos.trans hx).le hr).trans (slack_lower hx)

end OnWindow

lemma eight_le_cutoff : 8 ≤ cutoff := by
  have hm : 24 ≤ M₀ := by unfold M₀; exact le_add_of_nonneg_right (by positivity)
  unfold cutoff
  linarith [sq_nonneg M₀]

variable {ι : Type*} {s : Finset ι} {Q : ι → P} {w : ι → ℝ}

theorem Raw.globalize (h : Raw s Q w (Set.Icc 0 TraceTail.cutoff) b) (hb : 0 ≤ b) :
    SmithDual b := by
  obtain ⟨A,u,hn,hs,hp,_,_,_,hl⟩ := h.to_ordinary
  have hw : OnWindow A u b :=
    ⟨hn,hs,fun p h => (hp p h).le,hb,fun x hx => hl x ⟨hx.1,hx.2.trans eight_le_cutoff⟩⟩
  apply Raw.to_SmithDual (s:=A) (Q:=id) (w:=u)
  refine ⟨hn,hp,?_⟩
  intro x hx hr
  rcases le_or_gt x cutoff with h₁ | h₁
  · exact hl x ⟨hx,h₁⟩ hr
  exact (hw.far h₁ hr).trans (half_le_self (Set.mem_Ici.mp hx))

/-- If b is negative the empty list already works. -/
theorem Raw.globalize_any (h : Raw s Q w (Set.Icc 0 TraceTail.cutoff) b) :
    SmithDual b := by
  rcases le_total 0 b with hb | hb
  · exact h.globalize hb
  apply Raw.to_SmithDual (s:=∅) (Q:=id) (w:=fun _ => 1)
  refine ⟨by simp,by simp,fun x hx _ => ?_⟩
  simpa using hb.trans (Set.mem_Ici.mp hx)

theorem smithDual_iff_local :
    SmithDual b ↔ ∃ (n : ℕ) (Q : Fin n → P) (w : Fin n → ℝ),
      Raw Finset.univ Q w (Set.Icc 0 TraceTail.cutoff) b := by
  constructor
  · rintro ⟨n,Q,w,h⟩
    exact ⟨n,Q,w,h.1,h.2.1,fun x hx => h.2.2 x hx.1⟩
  rintro ⟨n,Q,w,h⟩
  exact h.globalize_any

#print axioms Raw.globalize
#print axioms smithDual_iff_local
end TraceNormalize
end
