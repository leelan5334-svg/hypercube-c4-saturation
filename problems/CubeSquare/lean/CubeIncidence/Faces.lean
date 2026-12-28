import CubeIncidence.Rank
import CubeSharp.Answer

/-! For distinct directions, the two plates at distance one are the
opposite faces normal to the third direction. -/
namespace CubeSquare.Incidence
open Finset
open scoped Classical
noncomputable section
variable {d : ℕ}

structure Layer (d : ℕ) where
  tone : Vertex d → Tone
  on : Vertex d → Fin d → Bool
  flip : ∀ x i, on (turn x i) i = on x i
  ends : ∀ x i, on x i → live (tone x)
  free : ∀ x i j, i≠j → on x i → on x j → on (turn x i) j → on (turn x j) i → False

namespace Layer
variable (L : Layer d) (x : Vertex d) (i j k : Fin d)

def face (x : Vertex d) (i j : Fin d) : Plate :=
  ⟨L.tone x,L.tone (turn x i),L.tone (turn (turn x i) j),L.tone (turn x j),
   L.on x i,L.on (turn x i) j,L.on (turn x j) i,L.on x j⟩

def links (x : Vertex d) (i j k : Fin d) : Links :=
  ⟨L.on x k,L.on (turn x i) k,L.on (turn (turn x i) j) k,L.on (turn x j) k⟩

def wing (x : Vertex d) (i j : Fin d) : Wing :=
  ⟨L.on x j,L.on (turn x i) j,L.on (turn x j) i,
   L.tone (turn x j),L.tone (turn (turn x i) j)⟩

def spot (x : Vertex d) (i j k : Fin d) : ℤ :=
  (cell (L.tone x) (L.tone (turn x i)) (L.on x i) (L.wing x i j) (L.wing x i k) : ℤ) - 18000000000

def score (x : Vertex d) (i j k : Fin d) : ℤ :=
  term (L.tone x) (L.tone (turn x i)) (L.on x i) (L.wing x i j) (L.wing x i k)

theorem edge : okEdge (L.tone x) (L.tone (turn x i)) (L.on x i) := by
  by_cases e : L.on x i
  · have e' := L.ends (turn x i) i (by rw [L.flip]; exact e)
    simp [okEdge,e,L.ends x i e,e']
  simp [okEdge,e]

theorem face_legal (h : i≠j) : legal (L.face x i j) := by
  have o := L.edge (turn x j) i
  rw [turn_comm x j i] at o
  have u := L.edge x i
  have v := L.edge (turn x i) j
  have z := L.edge x j
  rw [okEdge_swap] at z o
  have f := L.free x i j h
  simp only [legal,face,Bool.and_eq_true]
  exact ⟨⟨⟨⟨by grind,u⟩,v⟩,o⟩,z⟩

theorem ok (ik : i≠k) (jk : j≠k) :
    matchesAt (L.face x i j) (L.face (turn x k) i j) (L.links x i j k) := by
  have h0 := L.free x i k ik
  have h1 := L.free (turn x i) j k jk
  have h2 := L.free (turn x j) i k ik
  have h3 := L.free x j k jk
  have h := L.edge (turn (turn x i) j) k
  simp only [matchesAt,face,links,Bool.and_eq_true]
  rw [turn_comm x k i,turn_comm x k j,turn_comm (turn x i) k j]
  exact ⟨⟨⟨⟨⟨⟨⟨L.edge x k,L.edge (turn x i) k⟩,h⟩,L.edge (turn x j) k⟩,
    by grind⟩,by grind⟩,by rw [turn_comm x i j]; grind⟩,by grind⟩

theorem wing_back : L.wing (turn x i) i j = (L.wing x i j).rev := by
  simp only [wing,Wing.rev,turn_twice,turn_comm x i j,L.flip]

theorem spot_eq : L.spot x i j k = L.score x i j k + L.score (turn x i) i j k := by
  simp only [spot,score,L.wing_back,turn_twice,L.flip,cell_eq]
  ring

theorem spot_comm : L.spot x i k j = L.spot x i j k := by
  unfold spot
  rw [cell_comm]

theorem spot_back : L.spot (turn x i) i j k = L.spot x i j k := by
  rw [L.spot_eq,L.spot_eq x,turn_twice,add_comm]


theorem flip2 : L.on (turn (turn x i) j) i = L.on (turn x j) i := by
  rw [turn_comm,L.flip]

theorem flip3 : L.on (turn (turn (turn x i) j) k) i = L.on (turn (turn x j) k) i := by
  rw [turn_comm x i j,turn_comm (turn x j) i k,L.flip]

theorem cancel2 : turn (turn (turn x i) j) i = turn x j := by
  rw [turn_comm x i j,turn_twice]

theorem front :
    (horizontal (L.face x i j) (L.face (turn x k) i j) (L.links x i j k):ℤ) =
    72000000000 + L.spot x i j k + L.spot (turn x i) j i k +
    L.spot (turn (turn x i) j) i j k + L.spot (turn x j) j i k := by
  simp only [horizontal,face,links,spot,wing,Nat.cast_add,L.flip,L.flip2,
             turn_twice,cancel2]
  simp only [turn_comm,L.flip3]
  ring

theorem uprights :
    (transverse (L.face x i j) (L.face (turn x k) i j) (L.links x i j k):ℤ) =
    72000000000 + L.spot x k j i + L.spot (turn x i) k i j +
    L.spot (turn (turn x i) j) k j i + L.spot (turn x j) k i j := by
  simp only [transverse,face,links,spot,wing,Nat.cast_add,L.flip,L.flip2,
             turn_twice,cancel2]
  simp only [turn_comm]
  simp only [turn_twice,L.flip3]
  ring

theorem upper_flip :
    L.links (turn x k) i j k = L.links x i j k := by
  simp only [links,L.flip,L.flip2,turn_comm x k i,turn_comm (turn x i) k j]

#print axioms CubeSquare.Incidence.Layer.front
#print axioms CubeSquare.Incidence.Layer.uprights

end Layer
end
end CubeSquare.Incidence
