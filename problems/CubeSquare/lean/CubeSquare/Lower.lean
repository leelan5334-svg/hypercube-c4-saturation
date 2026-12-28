import CubeSquare.Moments
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp

/-! A lower bound for the number of edges in every square-saturated cube.
The first inequality retains the free degree cutoff. -/
namespace CubeSquare
open SimpleGraph Finset Filter
open scoped Classical
noncomputable section

def lowerConstant : ℝ := 1 + 2 * Real.sqrt 2

theorem lower_range : 3 < lowerConstant ∧ lowerConstant < 4 := by
  unfold lowerConstant
  constructor
  · linarith only [Real.one_lt_sqrt_two]
  · linarith only [Real.sqrt_two_lt_three_halves]

namespace Flow

theorem combine_cost {d p q w s a m n : ℝ}
    (hd : 0 < d) (hq : 0 ≤ q) (hw : 0 ≤ w) (ha : 0 ≤ a)
    (cut : 2*p+q ≤ 2*m) (part : s+a = d*n)
    (middle : 4*w+n*d^2 ≤ p*d^2+2*d*a+2*s)
    (cs : s^2 ≤ w*q) :
    (lowerConstant*d-2)*n ≤ d*m+(lowerConstant+1)*a := by
  have h : (Real.sqrt 2*d*s)^2 ≤ (4*w) * (q*d^2/2) := by
    rw [mul_pow,mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    nlinarith only [mul_le_mul_of_nonneg_left cs (sq_nonneg d)]
  have am := two_mul_le_add_of_sq_le_mul (by positivity) (by positivity) h
  have eq := congrArg (fun z => 2*Real.sqrt 2*d*z) part
  unfold lowerConstant
  apply le_of_mul_le_mul_left _ hd
  nlinarith only [middle,am,eq,mul_le_mul_of_nonneg_right cut (sq_nonneg d),part,ha]

variable {d : ℕ} (G : SimpleGraph (Vertex d)) (b : ℕ)

theorem cost (sat : Saturated G) (hd : 0 < d) :
    (lowerConstant*d-2)*(2:ℝ)^d ≤ d*(Nat.card G.edgeSet:ℝ)+(lowerConstant+1)*loss G b := by
  refine combine_cost (p:=(P G b:ℝ)) (q:=(Q G b:ℝ)) (w:=(B G b:ℝ)) (s:=(S G b:ℝ))
    (by exact_mod_cast hd) (by positivity) (by positivity) (by positivity)
    ?_ ?_ ?_ ?_
  · exact_mod_cast cut_budget G b sat.1
  · exact_mod_cast partition G b
  · exact_mod_cast middle_cost G b sat
  · exact_mod_cast aggregate G b

theorem counted (sat : Saturated G) (hd : 0 < d) :
    (b:ℝ)*(lowerConstant*d-2)*(2:ℝ)^d ≤
      (b*d+(lowerConstant+1)*(2*b+4*(b:ℝ)^2+4*d))*(Nat.card G.edgeSet:ℝ) := by
  have k : 0 ≤ lowerConstant+1 := by linarith only [lower_range.1]
  have lost : (b:ℝ)*loss G b ≤ (2*b+4*(b:ℝ)^2+4*d)*(Nat.card G.edgeSet:ℝ) := by
    exact_mod_cast loss_bound G b sat
  have c := mul_le_mul_of_nonneg_left (cost G b sat hd) (Nat.cast_nonneg (α:=ℝ) b)
  nlinarith only [c,mul_le_mul_of_nonneg_left lost k]

end Flow
variable {d M b : ℕ}

theorem lower_finite (m : Realizes d M) (hd : 0 < d) (b : ℕ) :
    (b:ℝ)*(lowerConstant*d-2)*(2:ℝ)^d ≤
      (b*d+(lowerConstant+1)*(2*b+4*(b:ℝ)^2+4*d))*(M:ℝ) := by
  obtain ⟨G,sat,rfl⟩ := m
  exact Flow.counted G b sat hd

theorem lower_fraction (m : Realizes d M) (hd : 0 < d) (hb : 0 < b) :
    (lowerConstant - 2/(d:ℝ)) /
        (1 + (lowerConstant+1)*(2+4*b+4*d/(b:ℝ))/d) ≤ (M:ℝ)/2^d := by
  have k : 0 < lowerConstant := by linarith only [lower_range.1]
  have dr : 0 < (d:ℝ) := by exact_mod_cast hd
  have br : 0 < (b:ℝ) := by exact_mod_cast hb
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  field_simp
  nlinarith only [lower_finite m hd b]

#print axioms CubeSquare.Flow.combine_cost
#print axioms CubeSquare.Flow.cost
#print axioms CubeSquare.lower_finite
#print axioms CubeSquare.lower_fraction
end
end CubeSquare
