import LocalParameters
import LocalPower
import LocalLiftMixed

/-! A single polynomial field can be chosen to charge every conjugate of
bounded local degree at any one of a prescribed finite set of primes.
The very same test charges the complex disk defects. -/
noncomputable section
open Real Polynomial TraceRoots TraceNormalize ChebUnit LocalPadic
open SweepLimit SweepBase SweepHeight SweepExceptional RadialRefund
open LocalLift (poly)
open scoped Classical
namespace LocalSieve

def small (p : Nat.Primes) (D : ℕ) (z : K p) : Prop :=
  ∃ Q : Polynomial ℚ_[p.val], Q ≠ 0 ∧ Q.natDegree ≤ D ∧ aeval z Q = 0

def count (R : P) (p : Nat.Primes) (D : ℕ) : ℕ :=
  ((LocalPlaces.roots R p).filter (small p D)).card

def charge (S : Finset Nat.Primes) (D : ℕ) (R : P) : ℝ :=
  ∑ p ∈ S, (count R p D:ℝ) * (log (p.val:ℝ) / D)

def defects (R : P) := ∑ z ∈ rootsOf R, defect z

lemma defects_nn (R : P) : 0 ≤ defects R :=
  Finset.sum_nonneg fun z _ => defect_nonneg z

lemma charge_nn (S : Finset Nat.Primes) (D : ℕ) (R : P) : 0 ≤ charge S D R :=
  Finset.sum_nonneg fun p _ => mul_nonneg (Nat.cast_nonneg _)
    (div_nonneg (LocalLayers.log_nonneg p) (Nat.cast_nonneg _))

variable {M l n D : ℕ} {R P₀ : P} {F : ℂ → ℂ}

theorem local_bound (hR : Factor R) (hM : 0 < M) (hl : l.Prime)
    (hnd : ¬l ∣ M) (hn : 2 ≤ n) (hne : R ≠ poly M l n)
    (p : Nat.Primes) (hD : 0 < D) (hm : p.val ∣ M)
    (hd : ∀ i : ℕ, 1 ≤ i → i ≤ D → p.val^i-1 ∣ n-1) :
    (count R p D:ℝ) * (log (p.val:ℝ)/D) ≤ LocalResultant.term R (poly M l n) p := by
  let t := log (p.val:ℝ) / D
  have hh := LocalCharge.bound hR (LocalLift.factor hM hl hnd hn) hne p
    ((LocalPlaces.roots R p).filter (small p D)) (Finset.filter_subset _ _) (exp_pos t)
  rw [log_exp] at hh
  apply hh
  intro z hz
  exact LocalLiftNorm.bound hM hn ((LocalLiftNorm.multiple p hm).trans (LocalPower.relax p hD))
    (LocalPower.bound p hD hn hd (Finset.mem_filter.mp hz).2)

theorem certificate (S : Finset Nat.Primes) (hD : 0 < D) (T : ℝ) :
    ∃ (P₀ : P) (a A : ℝ) (k : ℕ), a ∈ I ∧ 0 < A ∧ Factor P₀ ∧
      0 < SweepTests.total P₀ ∧ T < deficit (LocalBump.bump a A k) P₀ ∧
      ∀ R : P, Factor R → R ≠ P₀ →
        charge S D R ≤ log |((resultant R P₀ R.natDegree P₀.natDegree:ℤ):ℝ)| := by
  obtain ⟨M,l,n,hM,hl,hnd,hn,h⟩ := LocalParameters.choose S D
  obtain ⟨a,A,k,ha,hA,ht⟩ := LocalLiftNorm.force hM hl hnd hn T
  have hp := LocalLift.factor hM hl hnd hn
  refine ⟨poly M l n,a,A,k,ha,hA,hp,LocalLiftMixed.positive hM hl hnd hn,ht,?_⟩
  intro R hR hne
  exact (Finset.sum_le_sum fun p hmem => local_bound hR hM hl hnd hn hne p hD
    (h p hmem).1 (h p hmem).2).trans (LocalCharge.sum hR hp hne S)

def error (C : ℝ) (R : P) :=
  min (2*log ((R.natDegree:ℝ)+2) + 2 + 2*C)
    ((6+2*C)*R.natDegree*exp (-(R.natDegree:ℝ)*rebate R/2))

lemma joint (hF : Differentiable ℂ F) (hp : Low F P₀) {C L : ℝ}
    (hs : RadialControl.Strong F C) (hk : ChebExceptional.Ready F L)
    (hR : Factor R) (hne : R ≠ P₀) :
    weight F L P₀ * (log |((resultant R P₀ R.natDegree P₀.natDegree:ℤ):ℝ)|
      + defects R * SweepTests.total P₀ / 8) ≤
      R.natDegree * (score F R - value F) + error C R := by
  have ha := LocalLiftMixed.explicit hF hs hk hR hp hne
  have hb := RadialUnit.finite hF hs hk hR {P₀} (by simpa using hp) (by simpa using hne)
  rw [Finset.sum_singleton,RadialObjective.res,loss] at hb
  have hd := ChebOrbit.pos hR
  have ht := mul_le_mul_of_nonneg_left hb hd.le
  simp only [mul_add] at ht
  have he : (R.natDegree:ℝ) * weight F L P₀ *
      (log |((resultant R P₀ R.natDegree P₀.natDegree:ℤ):ℝ)| / R.natDegree +
        defects R / R.natDegree * SweepTests.total P₀ / 8) =
      weight F L P₀ * (log |((resultant R P₀ R.natDegree P₀.natDegree:ℤ):ℝ)| +
        defects R * SweepTests.total P₀ / 8) := by field_simp
  rw [error,← min_add_add_left,le_min_iff]
  unfold defects at he ⊢
  constructor <;> linarith

theorem prescribe (S : Finset Nat.Primes) (hD : 0 < D) :
    ∃ (a A : ℝ) (k d₀ : ℕ) (c b C : ℝ), a ∈ I ∧ 0 < A ∧ 0 < c ∧ 0 < b ∧ 0 ≤ C ∧
      ∀ R : P, Factor R → d₀ < R.natDegree →
      c * charge S D R + b * defects R ≤ R.natDegree *
        (score (LocalBump.bump a A k) R - value (LocalBump.bump a A k)) + error C R := by
  obtain ⟨P₀,a,A,k,ha,hA,hp,ht,hf,hq⟩ := certificate S hD 0
  have hF := LocalBump.smooth a A k
  have hl : Low (LocalBump.bump a A k) P₀ := ⟨hp,hf⟩
  obtain ⟨C,hs⟩ := RadialControl.strong hF
  obtain ⟨L,hk⟩ := ChebExceptional.ready hF
  have hw := (SweepExceptional.positive hF hk hl).2
  let w := weight (LocalBump.bump a A k) L P₀
  refine ⟨a,A,k,P₀.natDegree,w,w * SweepTests.total P₀ / 8,C,ha,hA,hw,
    by unfold w; positivity, hs.1, ?_⟩
  intro R hR hd
  have hn : R ≠ P₀ := fun e => hd.ne (congrArg natDegree e.symm)
  refine le_trans ?_ (joint hF hl hs hk hR hn)
  unfold w
  linarith [mul_le_mul_of_nonneg_left (hq R hR hn) hw.le]

#print axioms local_bound
#print axioms certificate
#print axioms joint
#print axioms prescribe
end LocalSieve
