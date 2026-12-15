import LocalChord
import LocalGauss

/-!
Polynomial tests of convergence to the Gauss point. Chordal distance
profiles yield a continuous map to normalized polynomial evaluations.
The root products retain every multiplicity, including in positive
characteristic.
-/
noncomputable section
open Polynomial LocalChord
namespace LocalProfile

def gauss (K : Type*) [NormedField K] (P : Polynomial K) := P.supNorm

variable {K : Type*} [NormedField K]

def profile (z : K) (P : Polynomial K) := ‖P.eval z‖ / (m z)^P.natDegree

def extend (v : Option K → ℝ) (P : Polynomial K) :=
  P.supNorm * (P.roots.map (fun a => v (some a))).prod

omit [NormedField K] in
private lemma continuous_product (s : Multiset K) :
    Continuous (fun v : Option K → ℝ => (s.map (fun a => v (some a))).prod) := by
  induction s using Multiset.induction_on with
  | empty => simpa using (continuous_const (X:=Option K → ℝ) (y:=(1:ℝ)))
  | cons a s ih =>
    simp only [Multiset.map_cons,Multiset.prod_cons]
    exact (continuous_apply (some a)).mul ih

theorem continuous_extend : Continuous (extend (K:=K)) :=
  continuous_pi fun P => continuous_const.mul (continuous_product P.roots)

theorem at_one : extend (fun _ : Option K => 1) = gauss K := by
  have h (s : Multiset K) : (s.map (fun _ => (1:ℝ))).prod = 1 := by
    induction s using Multiset.induction_on with
    | empty => simp
    | cons a s ih => simp only [Multiset.map_cons,Multiset.prod_cons,ih,one_mul]
  funext P
  rw [extend,h,mul_one,gauss]

lemma linear (z a : K) : m a * chord z (some a) = ‖z-a‖ / m z := by
  have hz := pos z
  have ha := pos a
  rw [chord]
  field_simp

variable [IsUltrametricDist K]

lemma product (s : Multiset K) (z : K) :
    (s.map (fun a => X-C a)).prod.supNorm * (s.map (fun a => chord z (some a))).prod =
      ‖(s.map (fun a => z-a)).prod‖ / (m z)^s.card := by
  induction s using Multiset.induction_on with
  | empty =>
    simp only [Multiset.map_zero,Multiset.prod_zero,Multiset.card_zero,pow_zero,
      div_one,mul_one,← C_1,supNorm_C,norm_one]
  | cons a s ih =>
    simp only [Multiset.map_cons,Multiset.prod_cons,Multiset.card_cons]
    rw [LocalGauss.mul_norm,LocalGauss.linear_norm,mul_mul_mul_comm,ih,norm_mul]
    change m a * chord z (some a) * _ = _
    rw [linear,div_mul_div_comm,pow_succ',mul_comm (m z)]

variable [IsAlgClosed K]

theorem at_chord (z : K) : extend (chord z) = profile z := by
  funext P
  have hs := IsAlgClosed.splits P
  have he := congrArg Polynomial.supNorm hs.eq_prod_roots
  rw [LocalGauss.mul_norm,supNorm_C] at he
  rw [extend,profile,he,mul_assoc,product,hs.eval_eq_prod_roots z,norm_mul,
    hs.natDegree_eq_card_roots,mul_div_assoc]

#print axioms LocalProfile.continuous_extend
#print axioms LocalProfile.at_one
#print axioms LocalProfile.at_chord
end LocalProfile

