import CubeSquare.Loss

/-! A discarded detour with low endpoints and a low internal vertex
can be charged to a low--low edge. These edges have not been charged to
the projected layers. -/
namespace CubeSquare.Sharp
open SimpleGraph Finset
open CubeSquare.Flow (P Q k p q countAt lowStep Side Inward Core High bigCount S loss
  sum_k edge_account flip_sum row_sum partition)
open scoped Classical
noncomputable section
variable {d : ℕ} (G : SimpleGraph (Vertex d)) (b : ℕ)

def unused (x : Vertex d) (i : Fin d) :=
  Uses G x i ∧ ¬High G b x ∧ ¬High G b (turn x i)
def R := ∑ x, ∑ i, hit (unused G b x i)
def short (x : Vertex d) (j : Fin d) :=
  if High G b x then 0 else lowStep G b x j

theorem exact_cut (sub : G ≤ host d) :
    2*P G b + Q G b + R G b = 2 * Nat.card G.edgeSet := by
  have step (x : Vertex d) :
      k G b x + p G b x + q G b x + (∑ i, hit (unused G b x i)) = (axes G x).card := by
    unfold k p q
    rw [←sum_add_distrib,←sum_add_distrib,←sum_add_distrib]
    change _ = (univ.filter (Uses G x)).card
    rw [←hit_eq_card]
    refine sum_congr rfl fun i _ => ?_
    by_cases e : Uses G x i
    · by_cases hi : High G b x <;> by_cases way : High G b (turn x i) <;>
        simp [Side,Inward,Core,unused,e,hi,way,hit]
    · simp [Side,Inward,Core,unused,e,hit]
  have all := sum_congr (s₁:=univ) rfl fun x _ => step x
  simp only [sum_add_distrib,sum_axes sub,sum_k] at all
  rw [two_mul]
  exact all

theorem short_row (x : Vertex d) :
    ∑ j, short G b x j ≤ b * ∑ i, hit (unused G b x i) := by
  by_cases hi : High G b x
  · simp [short,hi]
  simp only [short,hi,ite_false,lowStep,unused,not_false_eq_true,true_and]
  rw [sum_comm,mul_sum]
  refine sum_le_sum fun i _ => ?_
  by_cases e : Uses G x i
  · by_cases h : High G b (turn x i)
    · simp [e,h,hit]
    simp only [e, h, not_false_eq_true, true_and,hit_eq_card,hit_of,mul_one]
    exact le_of_not_gt h
  · simp [e,hit]

theorem short_cost : ∑ x, ∑ j, short G b x j ≤ b * R G b := by
  rw [R,mul_sum]
  exact sum_le_sum fun x _ => short_row G b x

theorem account (sat : Saturated G) (x : Vertex d) (j : Fin d) :
    1 ≤ countAt G b x j + hit (unused G b x j) + hit (High G b x) +
      hit (High G b (turn x j)) + short G b x j + short G b (turn x j) j := by
  by_cases u : High G b x
  · rw [hit_of u]; omega
  by_cases v : High G b (turn x j)
  · rw [hit_of v]; omega
  simpa only [short,unused,u,v,not_false_eq_true,and_self,and_true,ite_false] using edge_account G b sat x j

theorem loss_bound (sat : Saturated G) :
    loss G b ≤ (2*b+1)*R G b + 2*d*bigCount G b := by
  have all := sum_le_sum (s:=univ) fun x _ => sum_le_sum (s:=univ) fun j _ =>
    account G b sat x j
  simp_rw [sum_add_distrib] at all
  rw [flip_sum (short G b),flip_sum (fun y _ => hit (High G b y))] at all
  have hS : ∑ x, ∑ j, countAt G b x j = S G b := by simp_rw [←row_sum]; rfl
  have hH : ∑ x, ∑ _j : Fin d, hit (High G b x) = d * bigCount G b := by
    simp [bigCount,sum_const,←mul_sum]
  rw [hS,hH] at all
  have n : (∑ _x : Vertex d, ∑ _j : Fin d, 1 : ℕ) = d * 2^d := by simp [mul_comm]
  rw [n] at all
  have r : ∑ x, ∑ j, hit (unused G b x j) = R G b := rfl
  rw [r] at all
  nlinarith only [all,partition G b,short_cost G b]

#print axioms CubeSquare.Sharp.exact_cut
#print axioms CubeSquare.Sharp.short_cost
#print axioms CubeSquare.Sharp.loss_bound

end
end CubeSquare.Sharp
