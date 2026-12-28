import CubeSquare.Frame
import Mathlib.Tactic.FieldSimp

/-! A degree bound across the opposite endpoint of each edge suffices
to bound the total sum of degrees. Isolated vertices cost nothing. -/
namespace CubeSquare
open Finset
open scoped Classical
noncomputable section
variable {d : ℕ}
namespace Caps

def load (E : Vertex d → Fin d → Prop) (x : Vertex d) := ∑ i, hit (E x i)

theorem ratio {a b t u : ℕ} (tp : 0<t) (up : 0<u) (ta : u≤a) (ub : t≤b) :
    (2:ℝ) ≤ (a:ℝ)/t + (b:ℝ)/u := by
  have h : 2*t*u ≤ a*u+b*t := by
    nlinarith only [two_mul_le_add_sq t u,Nat.mul_le_mul_right u ta,Nat.mul_le_mul_right t ub]
  field_simp
  have cast : (2:ℝ)*t*u ≤ (a:ℝ)*u+(b:ℝ)*t := by exact_mod_cast h
  nlinarith only [cast]

theorem sum_bound (E : Vertex d → Fin d → Prop) (cost : Vertex d → ℕ)
    (sym : ∀ x i, E x i → E (turn x i) i)
    (pay : ∀ x i, E x i → load E (turn x i) ≤ cost x) :
    ∑ x, load E x ≤ ∑ x, cost x := by
  let w := fun x => (cost x : ℝ)/(load E x : ℝ)
  let f := fun x i => (hit (E x i) : ℝ) * w x
  have pos (x : Vertex d) (i : Fin d) (e : E x i) : 0 < load E x := by
    have h : hit (E x i) ≤ load E x := single_le_sum (f:=fun j => hit (E x j))
      (fun _ _ => Nat.zero_le _) (mem_univ i)
    rw [hit_of e] at h
    exact h
  have pair (x : Vertex d) (i : Fin d) :
      2 * (hit (E x i):ℝ) ≤ f x i + f (turn x i) i := by
    by_cases e : E x i
    · have e' := sym x i e
      have rev := pay _ _ e'
      rw [turn_twice] at rev
      simp only [f,hit_of e,hit_of e',Nat.cast_one,mul_one,one_mul]
      exact ratio (pos x i e) (pos _ _ e') (pay x i e) rev
    have n : ¬E (turn x i) i := fun u => e (by simpa using sym _ _ u)
    simp [f,miss_of e,miss_of n]
  have at_x (x : Vertex d) : ∑ i, f x i ≤ (cost x:ℝ) := by
    unfold f
    rw [←sum_mul,←Nat.cast_sum]
    change (load E x:ℝ)*((cost x:ℝ)/(load E x:ℝ)) ≤ _
    by_cases h : load E x=0
    · simp [h]
    exact le_of_eq (mul_div_cancel₀ _ (by exact_mod_cast h))
  have flip : ∑ x, ∑ i, f (turn x i) i = ∑ x, ∑ i, f x i := by
    rw [sum_comm,sum_comm (f:=f)]
    exact sum_congr rfl fun i _ => sum_turn i (fun x => f x i)
  have all := sum_le_sum (s:=univ) fun x _ => sum_le_sum (s:=univ) fun i _ => pair x i
  simp_rw [sum_add_distrib,←mul_sum] at all
  rw [flip] at all
  have total : ∑ x, ∑ i, (hit (E x i):ℝ) ≤ ∑ x, (cost x:ℝ) := by
    linarith only [all,sum_le_sum (s:=univ) fun x _ => at_x x]
  unfold load
  exact_mod_cast total

#print axioms CubeSquare.Caps.sum_bound
end Caps
end
end CubeSquare
