import CubeFlags.Local
import CubeSquare.Choice

/-! A projection layer carries selected middle edges. A reserved coordinate
translates the two endpoints to vertices isolated in this layer. -/
namespace CubeSquare.Flags
open Finset
open scoped Classical
noncomputable section
variable {d : ℕ}

structure Layer (d : ℕ) where
  on : Vertex d → Fin d → Bool
  reserve : Vertex d → Fin d → Fin d → Bool
  flip : ∀ x i, on (turn x i) i = on x i
  free : ∀ x i j, i ≠ j → on x i → on x j → on (turn x i) j → on (turn x j) i → False
  quiet : ∀ x i j, reserve x i j → ∀ k,
    on (turn x j) k = false ∧ on (turn (turn x i) j) k = false

namespace Layer
variable (L : Layer d) (x : Vertex d) (i j k : Fin d)

def tag : Tag :=
  flag (L.on x j) (L.on (turn x i) j) (L.on (turn x j) i) (L.reserve x i j)

def score : ℤ :=
  if L.on x i then H (L.tag x i j) (L.tag x i k)
  else absent (L.on x j) (L.on (turn x i) j) (L.on (turn x j) i)
              (L.on x k) (L.on (turn x i) k) (L.on (turn x k) i)

def basic : ℤ :=
  cell (L.on x i)
    (L.on x j) (L.on (turn x i) j) (L.on (turn x j) i)
    (L.on (turn x j) k) (L.on (turn (turn x i) j) k)
    (L.on x k) (L.on (turn x i) k) (L.on (turn x k) i)
    (L.on (turn x k) j) (L.on (turn (turn x i) k) j)

theorem allowed (h : L.reserve x i j) :
    possible (L.on x j) (L.on (turn x i) j) (L.on (turn x j) i)
      (L.on (turn x j) k) (L.on (turn (turn x i) j) k) := by
  obtain ⟨u,v⟩ := L.quiet x i j h j
  rw [L.flip] at u v
  rw [possible,u,v,(L.quiet x i j h i).1,(L.quiet x i j h k).1,(L.quiet x i j h k).2]
  rfl

theorem basic_le : L.basic x i j k ≤ L.score x i j k := by
  unfold basic cell score tag
  split
  · rw [←relax_local _ _ _ _ _ _ (L.allowed x i j k),
        ←relax_local _ _ _ _ _ _ (L.allowed x i k j)]
    exact floor_le _ _ _ _
  · exact le_rfl

def four : Quad :=
  ⟨L.on x i,L.on (turn x j) i,L.on (turn x k) i,L.on (turn (turn x j) k) i⟩

theorem clear_pair (ne : i ≠ j) :
    clear (L.four x i j k) (L.four x j k i) := by
  have h1 := L.free x i j ne
  have h2 := L.free (turn x k) i j ne
  simp only [clear,four,turn_comm x j k]
  grind

theorem valid_here (ij : i≠j) (jk : j≠k) (ki : k≠i) :
    valid (L.four x i j k) (L.four x j k i) (L.four x k i j) := by
  simp only [valid,L.clear_pair x i j k ij,L.clear_pair x j k i jk,L.clear_pair x k i j ki]
  rfl

theorem flip2 : L.on (turn (turn x i) j) i = L.on (turn x j) i := by
  rw [turn_comm,L.flip]

theorem flip3 : L.on (turn (turn (turn x i) j) k) i = L.on (turn (turn x j) k) i := by
  rw [turn_comm x i j,turn_comm (turn x j) i k,L.flip]

theorem cancel2 : turn (turn (turn x i) j) i = turn x j := by
  rw [turn_comm x i j,turn_twice]

theorem cancel3 : turn (turn (turn (turn x i) j) k) i = turn (turn x j) k := by
  rw [turn_comm x i j,turn_comm (turn x j) i k,turn_twice]

theorem strip_eq :
    strip (L.four x i j k) (L.four x j k i) (L.four x k i j) =
      L.basic x i j k + L.basic (turn x j) i j k +
      L.basic (turn x k) i j k + L.basic (turn (turn x j) k) i j k := by
  simp only [strip,four,basic,L.flip,L.flip2,L.flip3,turn_twice,cancel2,cancel3]
  simp only [turn_comm]

#print axioms CubeSquare.Flags.Layer.basic_le
#print axioms CubeSquare.Flags.Layer.valid_here
#print axioms CubeSquare.Flags.Layer.strip_eq
end Layer
end
end CubeSquare.Flags
