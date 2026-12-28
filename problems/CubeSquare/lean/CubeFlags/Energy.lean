import CubeFlags.Quadratic

/-! Endpoint and width contributions after the local score is summed. -/
namespace CubeSquare.Flags
open Finset
open scoped Classical
noncomputable section
variable {d : ℕ}

def tax (d t : ℤ) : ℤ := 36000*d*t + 8640*t^2
def reward (d t : ℤ) : ℤ := 69120*d^2*t - 72000*d*t^2 - 17280*t^3
def bonus (d w : ℤ) : ℤ := 45600*d^2 + widthTerm d w
def rate (d : ℤ) : ℤ := 57744*d^2-203040*d

theorem split_cost (d u v w : ℤ) :
    edgePoly d u v w = 11376*d^2 - tax d u - tax d v + bonus d w := by
  unfold edgePoly tax bonus
  ring

theorem reward_eq (d t : ℤ) :
    reward d t = 69120*d^2*t - 2*t*tax d t := by unfold reward tax; ring

theorem bonus_bound {d w : ℤ} (bound : w ≤ d) :
    w * bonus d w ≤ 7200*d^3 := by
  have h : 0 ≤ 800*(d-w)*(3*d-8*w)^2 :=
    mul_nonneg (mul_nonneg (by decide) (sub_nonneg.mpr bound)) (sq_nonneg _)
  unfold bonus widthTerm
  linarith only [h]

namespace Layer
variable (L : Layer d)

theorem rev_weight (f : Vertex d → ℤ) :
    ∑ x, ∑ i, ind (L.on x i)*f (turn x i) = ∑ x, L.deg x*f x := by
  rw [←Flow.flip_sum (fun x i => ind (L.on x i)*f (turn x i))]
  simp_rw [turn_twice,L.flip,←sum_mul]
  rfl

theorem all_edges :
    ∑ x, ∑ i, ind (L.on x i) * edgePoly d (L.deg x) (L.deg (turn x i)) (L.width x i) =
    11376*(d:ℤ)^2*L.total - (∑ x, L.deg x*tax d (L.deg x)) -
      (∑ x, L.deg x*tax d (L.deg x)) +
      ∑ x, ∑ i, ind (L.on x i)*bonus d (L.width x i) := by
  simp_rw [split_cost,mul_add,mul_sub,sum_add_distrib,sum_sub_distrib]
  rw [L.rev_weight (fun y => tax d (L.deg y))]
  simp_rw [←sum_mul]
  unfold total deg
  ring

theorem income :
    ∑ x, reward d (L.deg x) = 69120*(d:ℤ)^2*L.total -
      2*(∑ x, L.deg x*tax d (L.deg x)) := by
  simp_rw [reward_eq,sum_sub_distrib,mul_assoc,←mul_sum]
  unfold total deg
  ring

theorem energy :
    rate d * L.total ≤ (∑ x, reward d (L.deg x)) +
      ∑ x, ∑ i, ind (L.on x i)*bonus d (L.width x i) := by
  have b := sum_le_sum (s:=univ) fun x _ => sum_le_sum (s:=univ) fun i _ => L.edge_score x i
  rw [L.all_edges] at b
  rw [L.income,rate]
  linarith only [b,L.score_bound]

#print axioms CubeSquare.Flags.bonus_bound
#print axioms CubeSquare.Flags.Layer.energy
end Layer
end
end CubeSquare.Flags
