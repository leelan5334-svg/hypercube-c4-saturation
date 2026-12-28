import CubeIncidence.Enumerate
import CubeIncidence.Weights

/-! The aggregate estimate for all dimensions. Kernel-checked three-face
enumeration is used only through LocalValid. -/
namespace CubeSquare.Incidence
open SimpleGraph Finset Flow
open scoped Classical
noncomputable section
variable {d : ℕ} (G : SimpleGraph (Vertex d)) (b : ℕ)

theorem verified : LocalValid := local_nonnegative

theorem high_size : (b+1)*bigCount G b ≤ P G b + Q G b := by
  rw [bigCount,mul_sum,P,Q,←sum_add_distrib]
  refine sum_le_sum fun h _ => ?_
  by_cases high : High G b h
  · rw [hit_of high,mul_one]
    exact Sharp.high_degree G b h high
  rw [miss_of high,mul_zero]
  exact Nat.zero_le _

theorem discard (sat : Saturated G) (cut : d ≤ 22*(b+1)) :
    loss G b ≤ (2*b+1)*Sharp.R G b + 44*(P G b + Q G b) := by
  nlinarith only [Sharp.loss_bound G b sat,high_size G b,
    Nat.mul_le_mul_right (bigCount G b) cut]

theorem graph_bound (sat : Saturated G) (hd : 310 ≤ d) :
    20253349*d*2^d ≤ 5000000*(d+468)*Nat.card G.edgeSet := by
  let c := d/22
  have big : d ≤ 22*(c+1) := by unfold c; omega
  have hsmall : 4779602820*(2*(c:ℤ)+1) ≤ 450000000*(d:ℤ) := by
    unfold c
    omega
  have lost : (loss G c:ℤ) ≤ (2*(c:ℤ)+1)*Sharp.R G c + 44*((P G c:ℤ)+Q G c) := by
    exact_mod_cast discard G c sat big
  have e : 2*(P G c:ℤ)+Q G c+Sharp.R G c = 2*(Nat.card G.edgeSet:ℤ) := by
    exact_mod_cast Sharp.exact_cut G c sat.1
  have r : 20253349*(d:ℤ)*((2^d:ℕ):ℤ) ≤ 5000000*((d:ℤ)+468)*Nat.card G.edgeSet := by
    linarith only [combine c sat verified (by omega),lost,e,
      mul_le_mul_of_nonneg_right hsmall (Int.natCast_nonneg (Sharp.R G c)),
      Int.natCast_nonneg (P G c),Int.natCast_nonneg (Sharp.R G c),
      Int.natCast_nonneg (Nat.card G.edgeSet)]
  exact_mod_cast r

#print axioms CubeSquare.Incidence.verified
#print axioms CubeSquare.Incidence.high_size
#print axioms CubeSquare.Incidence.discard
#print axioms CubeSquare.Incidence.graph_bound
end
end CubeSquare.Incidence
