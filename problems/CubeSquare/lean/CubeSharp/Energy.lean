import CubeSharp.Quadratic

/-! A cubic bound on the middle-edge contribution. -/
namespace CubeSquare.Sharp
open Finset
open CubeSquare.Flags (Layer ind)
open scoped Classical
noncomputable section
variable {d : ℕ}

def tax (d t : ℤ) : ℤ := 5071950*d*t + 2340900*t^2
def reward (d t : ℤ) : ℤ := 10924200*d^2*t - 10143900*d*t^2 - 4681800*t^3
def bonus (d w : ℤ) : ℤ := 8843400*d^2 + widthTerm d w
def rate (d : ℤ) : ℤ := 9410418*d^2-23409000*d

theorem split_cost (d u v w : ℤ) :
    edgePoly d u v w = 1513782*d^2 - tax d u - tax d v + bonus d w := by
  unfold edgePoly tax bonus
  ring

theorem reward_eq (d t : ℤ) :
    reward d t = 10924200*d^2*t - 2*t*tax d t := by unfold reward tax; ring

theorem bonus_bound {d w : ℤ} (hd : 0 ≤ d) (hw : 0 ≤ w) :
    w * bonus d w ≤ 1170450*d^3 := by
  by_cases low : 20*w ≤ 9*d
  · have h : 0 ≤ (9*d-20*w)*(3*d-8*w)^2 :=
      mul_nonneg (sub_nonneg.mpr low) (sq_nonneg _)
    have c : 0 ≤ w * correction d w := mul_nonneg hw (sq_nonneg _)
    unfold bonus widthTerm
    linarith only [h,c]
  have hp : 0 ≤ 4590*w-2040*d := by omega
  let e := 20*w-9*d
  have he : 0 ≤ e := by unfold e; omega
  have h : 0 ≤ 81*d^3+27*d^2*e+4803*d*e^2+89*e^3 := by positivity
  unfold e at h
  unfold bonus widthTerm correction
  rw [max_eq_left hp]
  linarith only [h]

variable (L : Layer d)

theorem all_edges :
    ∑ x, ∑ i, ind (L.on x i) * edgePoly d (L.deg x) (L.deg (turn x i)) (L.width x i) =
    1513782*(d:ℤ)^2*L.total - (∑ x, L.deg x*tax d (L.deg x)) -
      (∑ x, L.deg x*tax d (L.deg x)) +
      ∑ x, ∑ i, ind (L.on x i)*bonus d (L.width x i) := by
  simp_rw [split_cost,mul_add,mul_sub,sum_add_distrib,sum_sub_distrib]
  rw [L.rev_weight (fun y => tax d (L.deg y))]
  simp_rw [←sum_mul]
  unfold Layer.total Layer.deg
  ring

theorem income :
    ∑ x, reward d (L.deg x) = 10924200*(d:ℤ)^2*L.total -
      2*(∑ x, L.deg x*tax d (L.deg x)) := by
  simp_rw [reward_eq,sum_sub_distrib,mul_assoc,←mul_sum]
  unfold Layer.total Layer.deg
  ring

theorem energy :
    rate d * L.total ≤ (∑ x, reward d (L.deg x)) +
      ∑ x, ∑ i, ind (L.on x i)*bonus d (L.width x i) := by
  have b := sum_le_sum (s:=univ) fun x _ => sum_le_sum (s:=univ) fun i _ => edge_score L x i
  rw [all_edges L] at b
  rw [income L,rate]
  linarith only [b,score_bound L]

#print axioms CubeSquare.Sharp.bonus_bound
#print axioms CubeSquare.Sharp.energy
end
end CubeSquare.Sharp
