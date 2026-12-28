import CubeFlags.Projection
import CubeSquare.Loss
import Mathlib.Tactic.Positivity

/-! Tangents at one half and one third. The integer k is either at most
two or at least three. Unserved directions are charged separately. -/
namespace CubeSquare.Flags
open Flow SimpleGraph Finset
open scoped Classical
noncomputable section
variable {d : ℕ} (G : SimpleGraph (Vertex d)) (b : ℕ)

theorem half {D t : ℤ} (hd : 0≤D) (ht : 0≤t) :
    reward D t ≤ 22320*D^3 - 15840*D^2*t := by
  have s : 0 ≤ (2*t-D)^2*(4320*t+22320*D) := by positivity
  unfold reward
  linarith only [s]

theorem third {D t : ℤ} (hd : 0≤D) (ht : 0≤t) :
    reward D t ≤ 9280*D^3 + 15360*D^2*t := by
  have s : 0 ≤ (3*t-D)^2*(1920*t+9280*D) := by positivity
  unfold reward
  linarith only [s]

theorem tangent (x : Vertex d) (a : Fin d) :
    reward d (t G b x a) ≤ 22320*(d:ℤ)^3*hit (Side G b x a) - 15840*(d:ℤ)^2*t G b x a ∧
    reward d (t G b x a) ≤ 9280*(d:ℤ)^3*hit (Side G b x a) + 15360*(d:ℤ)^2*t G b x a := by
  by_cases h : Side G b x a
  · rw [hit_of h,Nat.cast_one,mul_one,mul_one]
    exact ⟨half (by positivity) (by positivity),third (by positivity) (by positivity)⟩
  rw [miss_of h,only_side G b x a h]
  simp [reward]

theorem integer_budget (x : Vertex d) :
    (∑ a, reward d (t G b x a)) + 15840*(d:ℤ)^2*s G b x ≤
      14400*(d:ℤ)^3*k G b x + 15840*(d:ℤ)^3 := by
  have sd : (s G b x:ℤ) ≤ d := by exact_mod_cast row_le G b x
  by_cases small : k G b x ≤ 2
  · have u := sum_le_sum (s:=univ) fun a _ => (tangent G b x a).1
    rw [sum_sub_distrib,←mul_sum,←mul_sum,←Nat.cast_sum,←Nat.cast_sum] at u
    change _ ≤ 22320*(d:ℤ)^3*k G b x - 15840*(d:ℤ)^2*s G b x at u
    have c : (k G b x:ℤ) ≤ 2 := by exact_mod_cast small
    linarith only [u,mul_le_mul_of_nonneg_left c (show 0≤(d:ℤ)^3 by positivity)]
  have u := sum_le_sum (s:=univ) fun a _ => (tangent G b x a).2
  rw [sum_add_distrib,←mul_sum,←mul_sum,←Nat.cast_sum,←Nat.cast_sum] at u
  change _ ≤ 9280*(d:ℤ)^3*k G b x + 15360*(d:ℤ)^2*s G b x at u
  have c : (3:ℤ) ≤ k G b x := by exact_mod_cast (show 3≤k G b x by omega)
  linarith only [u,mul_le_mul_of_nonneg_left c (show 0≤(d:ℤ)^3 by positivity),
    mul_le_mul_of_nonneg_left sd (sq_nonneg (d:ℤ))]

theorem total_reward :
    (∑ x, ∑ a, reward d (t G b x a)) ≤
      14400*(d:ℤ)^3*P G b + 15840*(d:ℤ)^2*loss G b := by
  have u := sum_le_sum (s:=univ) fun x _ => integer_budget G b x
  rw [sum_add_distrib,sum_add_distrib,←mul_sum,←mul_sum,←Nat.cast_sum,←Nat.cast_sum,sum_k,
      sum_const,nsmul_eq_mul,card_univ,card_vertices] at u
  change _ + 15840*(d:ℤ)^2*S G b ≤ 14400*(d:ℤ)^3*P G b + ((2^d:ℕ):ℤ)*(15840*(d:ℤ)^3) at u
  have eq : (S G b:ℤ) + loss G b = d*((2^d:ℕ):ℤ) := by exact_mod_cast partition G b
  linarith only [u,congrArg (fun y => 15840*(d:ℤ)^2*y) eq]

theorem integer_lower (sat : Saturated G) :
    401*(d:ℤ)^2*((2^d:ℕ):ℤ) ≤ 100*(d:ℤ)^2*Nat.card G.edgeSet +
       511*(d:ℤ)*loss G b + 1410*d*((2^d:ℕ):ℤ) := by
  have p := projected (b:=b) (sat:=sat)
  unfold rate at p
  have n : (S G b:ℤ) + loss G b = d*((2^d:ℕ):ℤ) := by exact_mod_cast partition G b
  have q : 2*(P G b:ℤ)+Q G b ≤ 2*(Nat.card G.edgeSet:ℤ) := by exact_mod_cast cut_budget G b sat.1
  by_cases z : d=0
  · simp [z]
  have pos : 0 < (d:ℤ) := by exact_mod_cast (Nat.pos_of_ne_zero z)
  apply le_of_mul_le_mul_left _ pos
  have term := mul_le_mul_of_nonneg_left q (show 0≤(d:ℤ)^3 by positivity)
  have e : (S G b:ℤ) ≤ (d:ℤ)*((2^d:ℕ):ℤ) := by exact_mod_cast total_le G b
  linarith only [p,n,total_reward G b,term,mul_le_mul_of_nonneg_left e pos.le,
    congrArg (fun y => (d:ℤ)^2*y) n]

#print axioms CubeSquare.Flags.integer_budget
#print axioms CubeSquare.Flags.total_reward
#print axioms CubeSquare.Flags.integer_lower

end
end CubeSquare.Flags
