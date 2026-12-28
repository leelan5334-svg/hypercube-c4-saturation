import CubeSharp.Energy
import CubeSharp.Slack

/-! For short spokes and lightly used middle edges, retain a linear part
of the gap to each of the two tangent bounds and the width bound. -/
namespace CubeSquare.Sharp

theorem half {D t q : ℤ} (hd : 0≤D) (ht : 0≤t) (hq : t≤q) :
    reward D t + 39015*D^2*max (3*D-10*q) 0 ≤ 3706425*D^3 - 2731050*D^2*t := by
  have s : 0 ≤ (2*t-D)^2*(1170450*t+3706425*D) := by positivity
  unfold reward
  by_cases k : 3*D-10*q ≤ 0
  · rw [max_eq_right k]
    linarith only [s]
  rw [max_eq_left (le_of_not_ge k)]
  have lower : 8*D*(3*D-10*q) ≤ 25*(2*t-D)^2 := by
    linarith only [sq_nonneg (D-10*t),mul_le_mul_of_nonneg_left hq hd]
  linarith only [mul_le_mul_of_nonneg_left lower hd,
    mul_nonneg (sq_nonneg (2*t-D)) ht,mul_nonneg (sq_nonneg (2*t-D)) hd]

theorem third {D t q : ℤ} (hd : 0≤D) (ht : 0≤t) (hq : t≤q) :
    reward D t + 39015*D^2*max (3*D-10*q) 0 ≤ 1473900*D^3 + 2601000*D^2*t := by
  have s : 0 ≤ (3*t-D)^2*(520200*t+1473900*D) := by positivity
  unfold reward
  by_cases k : 3*D-10*q ≤ 0
  · rw [max_eq_right k]
    linarith only [s]
  rw [max_eq_left (le_of_not_ge k)]
  have lower : 3*D*(3*D-10*q) ≤ 25*(3*t-D)^2 := by
    linarith only [sq_nonneg (4*D-15*t),mul_le_mul_of_nonneg_left hq hd]
  linarith only [mul_le_mul_of_nonneg_left lower hd,
    mul_nonneg (sq_nonneg (3*t-D)) ht,mul_nonneg (sq_nonneg (3*t-D)) hd]

theorem spare {d w p : ℤ} (hd : 0 ≤ d) (hw : 0 ≤ w) (hp : w ≤ p) :
    w * bonus d w + 39015*d^2*max (3*d-9*p) 0 ≤ 1170450*d^3 := by
  by_cases h : 3*d-9*p ≤ 0
  · rw [max_eq_right h,mul_zero,add_zero]
    exact bonus_bound hd hw
  rw [max_eq_left (le_of_not_ge h)]
  have a : 7*d ≤ 3*(9*d-20*w) := by omega
  have b : 32*d*(d-3*w) ≤ 9*(3*d-8*w)^2 := by
    linarith only [sq_nonneg (7*d-24*w)]
  have c : 0 ≤ w * correction d w := mul_nonneg hw (sq_nonneg _)
  have low : 0 ≤ d-3*w := by omega
  unfold bonus widthTerm
  linarith only [mul_le_mul_of_nonneg_right a (sq_nonneg (3*d-8*w)),
    mul_le_mul_of_nonneg_left b hd,c,mul_nonneg (sq_nonneg d) low,
    mul_le_mul_of_nonneg_left hp (sq_nonneg d)]

#print axioms CubeSquare.Sharp.half
#print axioms CubeSquare.Sharp.third
#print axioms CubeSquare.Sharp.spare
end CubeSquare.Sharp
