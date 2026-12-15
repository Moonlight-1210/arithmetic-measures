import TraceEmbedding
import WeightedEnergy
import LogStrict
/-!
Arithmetic special case. This file constructs the circle measures in
the conditional finite argument and derives the actual energy conclusion.
No inequality for an abstract number E is postulated in the final theorem.
-/
noncomputable section
open MeasureTheory Real Finset
open TraceRoots TraceBridge TraceArcsine TracePoisson
open scoped Classical
namespace TraceClosure
open TraceCircleMeasure LogMixture

def row (p : P) (y : ℝ) : Measure ℂ :=
  mix (rootsOf p) (fun _ => 1) (fun z => ω z (y^2))

instance (p : P) (y : ℝ) : IsFiniteMeasure (row p y) := by
  unfold row
  exact LogMixture.finite _ (fun _ _ => by infer_instance)

lemma row_null (p : P) {y : ℝ} (hy : 0 < y) : NullSingletonClass (row p y) := by
  unfold row
  exact diffuse _ (fun z _ => no_atom z (by positivity))

lemma row_tail (p : P) (y : ℝ) :
    Integrable (fun x => log (LogKernel.d x)) (row p y) := by
  unfold row
  exact LogMixture.integrable _ (fun z _ => tail_int z _)

lemma row_mass {p : P} (hp : (p.aroots ℂ).Nodup) (y : ℝ) :
    (row p y).real Set.univ = (p.natDegree:ℝ) := by
  unfold row
  rw [LogMixture.mass (fun _ _ => zero_le_one) (fun _ _ => by infer_instance)]
  simp [count_roots hp]

lemma inner (z : ℂ) (q : P) {y t : ℝ} (hy : 0 < y) (ht : 0 < t) :
    LogKernel.good (ω z (y^2)) (row q t) ∧
    LogKernel.energy (ω z (y^2)) (row q t) =
      ∑ w ∈ rootsOf q, pair z w (y^2) (t^2) := by
  unfold row
  have h := LogMixture.right (ν:=ω z (y^2)) (s:=rootsOf q) (w:=fun _ => 1)
    (f:=fun w => ω w (t^2)) (fun _ _ => zero_le_one) (fun _ _ => by infer_instance)
    (fun w _ => circle_good z w (by positivity) (by positivity))
  refine ⟨h.1,h.2.trans ?_⟩
  refine sum_congr rfl fun w _ => ?_
  rw [one_mul,circle_energy z w (by positivity) (by positivity)]

lemma block (p q : P) {y t : ℝ} (hy : 0 < y) (ht : 0 < t) :
    LogKernel.good (row p y) (row q t) ∧
    LogKernel.energy (row p y) (row q t) =
      pairBlock (rootsOf p) (rootsOf q) (y^2) (t^2) := by
  have h := LogMixture.left (ν:=row q t) (s:=rootsOf p) (w:=fun _ => 1)
    (f:=fun z => ω z (y^2)) (fun _ _ => zero_le_one) (fun _ _ => by infer_instance)
    (fun z _ => (inner z q hy ht).1)
  refine ⟨h.1,h.2.trans ?_⟩
  unfold pairBlock
  refine sum_congr rfl fun z _ => ?_
  rw [one_mul,(inner z q hy ht).2]

open TraceEmbedding
variable {μ : Measure ℝ} [IsProbabilityMeasure μ] [NullSingletonClass μ]

omit [NullSingletonClass μ] in
lemma cross (hm : TraceSupport.Arithmetic μ) (p : P) {y : ℝ} (hy : 0 < y) :
    LogKernel.good (emb μ) (row p y) ∧
    LogKernel.energy (emb μ) (row p y) = average μ p y - logLead p := by
  have h := LogMixture.right (ν:=emb μ) (s:=rootsOf p) (w:=fun _ => 1)
    (f:=fun w => ω w (y^2)) (fun _ _ => zero_le_one) (fun _ _ => by infer_instance)
    (fun w _ => mixed_good _ (TraceEmbedding.first_int hm) w (by positivity))
  refine ⟨h.1,h.2.trans ?_⟩
  simp only [one_mul]
  exact mixed_sum hm p hy

theorem energy_input (hm : TraceSupport.Arithmetic μ) (hi : TraceGood.finiteLog μ) :
    TraceOsc.EnergyInput μ (TraceEmbedding.energy μ) := by
  intro A a b ho _ B hb w Y hw hy
  let f := fun p => row p (Y p)
  have hd (p : P) (hp : p ∈ B) := ho.simple p (hb hp)
  have hm' : TraceBridge.mass B w = ∑ p ∈ B, w p * (f p).real Set.univ := by
    apply sum_congr rfl
    intro p hp
    rw [show f p = row p (Y p) from rfl,row_mass (hd p hp)]
  have h := weighted (emb μ) (TraceEmbedding.tail_int hm) (emb_good hi) hw
    (f:=f) (fun _ _ => by unfold f; infer_instance)
    (fun p hp => row_null p (hy p hp)) (fun p _ => row_tail p _)
    (fun p hp => (cross hm p (hy p hp)).1)
    (fun p hp q hq => (block p q (hy p hp) (hy q hq)).1) hm'
  have hc : (∑ i ∈ B, w i * LogKernel.energy (emb μ) (f i)) =
      mixed μ B w Y - ∑ p ∈ B, w p * logLead p := by
    unfold mixed
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun p hp => ?_
    unfold f
    rw [(cross hm p (hy p hp)).2,mul_sub]
  have hs : (∑ i ∈ B, ∑ j ∈ B, w i * w j * LogKernel.energy (f i) (f j)) =
      ∑ i ∈ B, ∑ j ∈ B, w i * w j *
        pairBlock (rootsOf i) (rootsOf j) ((Y i)^2) ((Y j)^2) := by
    refine sum_congr rfl fun i hi' => sum_congr rfl fun j hj => ?_
    unfold f
    rw [(block i j (hy i hi') (hy j hj)).2]
  rw [hc,hs,emb_energy] at h
  exact h

theorem vanishing (hm : TraceSupport.Arithmetic μ) (hi : TraceGood.finiteLog μ)
    (hpos : 0 ≤ TraceEmbedding.energy μ) (h : TraceOsc.Sharp μ) :
    TraceEmbedding.energy μ = 0 :=
  TraceGood.vanishing hm hi hpos (energy_input hm hi) h

#print axioms block
#print axioms energy_input
#print axioms vanishing
end TraceClosure
