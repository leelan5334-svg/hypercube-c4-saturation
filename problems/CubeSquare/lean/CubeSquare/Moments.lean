import CubeSquare.Loss
import CubeSquare.Wedges
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Positivity

/-! Integrality of the number of high neighbours yields a stronger inequality
than applying Cauchy–Schwarz once over all low vertices. -/
namespace CubeSquare.Flow
open SimpleGraph Finset
open scoped Classical
noncomputable section
variable {d : ℕ} (G : SimpleGraph (Vertex d)) (b : ℕ)

theorem vertex_moment (x : Vertex d) :
    (s G b x)^2 ≤ k G b x * ∑ i, (t G b x i)^2 := by
  unfold s k
  refine sum_sq_le_sum_mul_sum_of_sq_le_mul univ (fun _ _ => Nat.zero_le _)
    (fun _ _ => Nat.zero_le _) (fun i _ => ?_)
  by_cases h : Side G b x i
  · rw [hit_of h,one_mul]
  rw [only_side G b x i h]
  simp


theorem integer_step {a k d s : ℕ} (le : s ≤ d) (cs : s^2 ≤ k*a) :
    6*d*s ≤ 6*a+(k+1)*d^2 := by
  have unit := two_mul_le_add_sq d s
  by_cases z : k=0
  · subst k
    have zero : s=0 := by simpa using cs
    simp [zero]
  by_cases o : k=1
  · subst k
    have l := two_mul_le_add_sq d (2*s)
    nlinarith only [cs,l,Nat.zero_le (d^2)]
  have lo : 2 ≤ k := by omega
  have integral : 5*k ≤ k^2+6 := by
    by_cases e : k=2
    · subst k; decide
    have m : 3 ≤ k := by omega
    obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le m
    nlinarith
  have cmp : k*d*s+2*d^2 ≤ k*d^2+2*d*s := by
    have diff := Nat.mul_le_mul_left (k-2) (Nat.mul_le_mul_left d le)
    have e := Nat.sub_add_cancel lo
    nlinarith only [diff,congrArg (fun n => n*d*s) e,congrArg (fun n => n*d^2) e]
  refine Nat.le_of_mul_le_mul_left ?_ (show 0<k by omega)
  nlinarith only [cmp,cs,unit,Nat.mul_le_mul_right (d^2) integral]

theorem degree_step : 6*d*S G b ≤ 6*A G b + (P G b+2^d)*d^2 := by
  have row (x : Vertex d) := integer_step (row_le G b x) (vertex_moment G b x)
  have all := sum_le_sum (s:=univ) fun x _ => row x
  rw [←mul_sum,sum_add_distrib,←mul_sum,←sum_mul,sum_add_distrib,sum_k] at all
  rw [sum_const,smul_eq_mul,mul_one,card_univ,card_vertices] at all
  exact all

theorem middle_cost (sat : Saturated G) :
    4*B G b + 2^d*d^2 ≤ P G b*d^2 + 2*d*loss G b + 2*S G b := by
  have n := congrArg (fun z => 2*d*z) (partition G b)
  nlinarith only [n,degree_step G b,charge_bound G b sat]

theorem aggregate : (S G b)^2 ≤ B G b * Q G b := by
  rw [←weight_sum,B,Q]
  refine sum_sq_le_sum_mul_sum_of_sq_le_mul univ (fun _ _ => Nat.zero_le _)
    (fun _ _ => Nat.zero_le _) (fun h _ => ?_)
  have e := Nat.mul_le_mul_left (W G b h) (W_le G b h)
  nlinarith only [e]

#print axioms CubeSquare.Flow.vertex_moment
#print axioms CubeSquare.Flow.integer_step
#print axioms CubeSquare.Flow.degree_step
#print axioms CubeSquare.Flow.middle_cost
#print axioms CubeSquare.Flow.aggregate
end
end CubeSquare.Flow
