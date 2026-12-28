import CubeSharp.Remainder
import CubeFlags.Projection

/-! Unused capacity of spokes and middle edges at high vertices.
No minimum degree is imposed on the saturated graph. -/
namespace CubeSquare.Sharp
open SimpleGraph Finset Flow
open CubeSquare.Flags (Carries projection ind bit_hit)
open scoped Classical
noncomputable section
variable {d : ℕ} (G : SimpleGraph (Vertex d)) (b : ℕ)

def flank (h : Vertex d) := max (3*(d:ℤ) - 10*q G b h) 0
def radial (h : Vertex d) := max (3*(d:ℤ) - 9*p G b h) 0
def Zs := ∑ h, (p G b h:ℤ)*flank G b h
def Zm := ∑ h, (q G b h:ℤ)*radial G b h
def saving (x : Vertex d) (a : Fin d) := (hit (Side G b x a):ℤ)*flank G b (turn x a)

theorem saving_sum : ∑ x, ∑ a, saving G b x a = Zs G b := by
  rw [←flip_sum (saving G b)]
  have back (h : Vertex d) (a : Fin d) :
      saving G b (turn h a) a = (hit (Inward G b h a):ℤ)*flank G b h := by
    simp only [saving,←inward_back,turn_twice]
  simp only [back,Zs,p,Nat.cast_sum,sum_mul]

theorem high_degree (h : Vertex d) (high : High G b h) :
    b < p G b h + q G b h := by
  unfold High at high
  apply lt_of_lt_of_eq high
  unfold p q
  rw [←sum_add_distrib]
  change (univ.filter (Uses G h)).card = _
  rw [←hit_eq_card]
  refine sum_congr rfl fun j _ => ?_
  by_cases on : High G b (turn h j) <;> by_cases e : Uses G h j <;>
    simp [Inward,Core,show High G b h from high,on,e,hit]

theorem recover {D u v : ℤ} (hu : 0 ≤ u) (hv : 0 ≤ v) (large : 190 ≤ u+v) :
    2842*D ≤ 5*(u*max (3*D-10*v) 0 + v*max (3*D-9*u) 0) + 4500*(u+v) := by
  let z := u*max (3*D-10*v) 0 + v*max (3*D-9*u) 0
  have nz : 0 ≤ z := add_nonneg (mul_nonneg hu (le_max_right _ _))
    (mul_nonneg hv (le_max_right _ _))
  have bound : (u+v)*(12*D-19*(u+v)) ≤ 4*z := by
    unfold z
    linarith only [sq_nonneg (u-v),mul_le_mul_of_nonneg_left (le_max_left (3*D-10*v) 0) hu,
      mul_le_mul_of_nonneg_left (le_max_left (3*D-9*u) 0) hv]
  change 2842*D ≤ 5*z+4500*(u+v)
  by_cases h : 0 ≤ 12*D-19*(u+v)
  · have b : 2842 ≤ 15*(u+v) := by omega
    linarith only [bound,large,mul_le_mul_of_nonneg_right b h]
  linarith only [h,nz,large]

theorem at_vertex (hb : 189 ≤ b) (h : Vertex d) :
    2842*(d:ℤ)*hit (High G b h) ≤
    5*((p G b h:ℤ)*flank G b h + (q G b h:ℤ)*radial G b h) +
    4500*((p G b h:ℤ)+q G b h) := by
  by_cases hi : High G b h
  · rw [hit_of hi,Nat.cast_one,mul_one]
    apply recover (Int.natCast_nonneg _) (Int.natCast_nonneg _)
    have hh := high_degree G b h hi
    omega
  rw [miss_of hi,Nat.cast_zero,mul_zero]
  apply add_nonneg
  · exact mul_nonneg (by decide) (add_nonneg (mul_nonneg (Int.natCast_nonneg _) (le_max_right _ _))
      (mul_nonneg (Int.natCast_nonneg _) (le_max_right _ _)))
  positivity

theorem recovery (hb : 189 ≤ b) :
    2842*(d:ℤ)*bigCount G b ≤ 5*(Zs G b + Zm G b) + 4500*((P G b:ℤ)+Q G b) := by
  have h := sum_le_sum (s:=univ) fun x _ => at_vertex G b hb x
  simp only [sum_add_distrib,←mul_sum] at h
  simpa only [bigCount,Zs,Zm,P,Q,Nat.cast_sum] using h

theorem width_le (sat : Saturated G) (h : Vertex d) (i : Fin d) :
    (∑ a, ind ((projection sat b a).on h i)) ≤ (p G b h:ℤ) := by
  unfold p
  rw [Nat.cast_sum]
  refine sum_le_sum fun a _ => ?_
  change ind (decide (Carries G b a h i)) ≤ _
  rw [bit_hit]
  apply Int.ofNat_le.mpr
  exact hit_le fun w => by
    refine ⟨?_,w.core.2.1,w.low.1⟩
    simpa using uses_back w.1.path.first

#print axioms CubeSquare.Sharp.saving_sum
#print axioms CubeSquare.Sharp.recover
#print axioms CubeSquare.Sharp.recovery
#print axioms CubeSquare.Sharp.width_le
end
end CubeSquare.Sharp
