import CubeFlags.Layer

/-! Translate each three-dimensional face over the whole cube and then
cycle its three active directions. -/
namespace CubeSquare.Flags
open Finset
open scoped Classical
noncomputable section
variable {d : ℕ}

def Good (i j k : Fin d) := i≠j ∧ j≠k ∧ k≠i

theorem Good.cycle {i j k : Fin d} (h : Good i j k) : Good j k i :=
  ⟨h.2.1,h.2.2,h.1⟩

theorem cyclic_sum (g : Fin d → Fin d → Fin d → ℤ) :
    (∑ i, ∑ j, ∑ k, g j k i) = ∑ i, ∑ j, ∑ k, g i j k := by
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

theorem rotate_out (g : Vertex d → Fin d → Fin d → Fin d → ℤ) :
    (∑ x, ∑ i, ∑ j, ∑ k, g x i j k) = ∑ i, ∑ j, ∑ k, ∑ x, g x i j k := by
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

namespace Layer
variable (L : Layer d) (i j k : Fin d)

def part (x : Vertex d) (i j k : Fin d) :=
  if Good i j k then L.score x i j k else 0

def slice (i j k : Fin d) := ∑ x, L.part x i j k

theorem copies :
    ∑ x, strip (L.four x i j k) (L.four x j k i) (L.four x k i j) =
      4 * ∑ x, L.basic x i j k := by
  simp_rw [L.strip_eq,sum_add_distrib]
  rw [sum_turn j (fun x => L.basic x i j k),sum_turn k (fun x => L.basic x i j k),
    sum_turn j (fun x => L.basic (turn x k) i j k),sum_turn k (fun x => L.basic x i j k)]
  ring

theorem grouped :
    0 ≤ L.slice i j k + L.slice j k i + L.slice k i j := by
  by_cases g : Good i j k
  · have cube (x : Vertex d) := local_nonnegative _ _ _ (L.valid_here x i j k g.1 g.2.1 g.2.2)
    have all := sum_nonneg (s:=univ) fun x _ => cube x
    rw [sum_add_distrib,sum_add_distrib,L.copies,L.copies,L.copies] at all
    simp only [slice,part,g,g.cycle,g.cycle.cycle,ite_true]
    have h (a b c : Fin d) : ∑ x, L.basic x a b c ≤ ∑ x, L.score x a b c :=
      sum_le_sum fun x _ => L.basic_le x a b c
    linarith only [all,h i j k,h j k i,h k i j]
  · have n : ¬Good j k i := fun h => g h.cycle.cycle
    have m : ¬Good k i j := fun h => g h.cycle
    simp [slice,part,g,n,m]

theorem global_nonnegative : 0 ≤ ∑ x, ∑ i, ∑ j, ∑ k, L.part x i j k := by
  have all := sum_nonneg (s:=univ) fun a _ => sum_nonneg (s:=univ) fun b _ =>
    sum_nonneg (s:=univ) fun c _ => L.grouped a b c
  simp_rw [sum_add_distrib] at all
  rw [cyclic_sum (fun a b c => L.slice b c a),cyclic_sum L.slice] at all
  rw [rotate_out]
  change 0 ≤ ∑ i, ∑ j, ∑ k, L.slice i j k
  omega

#print axioms CubeSquare.Flags.Layer.grouped
#print axioms CubeSquare.Flags.Layer.global_nonnegative
end Layer
end
end CubeSquare.Flags
