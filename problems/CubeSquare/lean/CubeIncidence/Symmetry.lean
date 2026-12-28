import CubeIncidence.Cube
import CubeIncidence.Entries

/-! The six faces of a coloured cube can be inspected from any side.
The proof below uses only explicit permutations of the four corners. -/
namespace CubeSquare.Incidence
open Tone
noncomputable section

def Plate.rot (P : Plate) : Plate := ⟨P.b,P.c,P.d,P.a,P.v,P.w,P.z,P.u⟩
def Links.rot (X : Links) : Links := ⟨X.b,X.c,X.d,X.a⟩
def Plate.rev (P : Plate) : Plate := ⟨P.a,P.d,P.c,P.b,P.z,P.w,P.v,P.u⟩
def Links.rev (X : Links) : Links := ⟨X.a,X.d,X.c,X.b⟩

def side (P T : Plate) (X : Links) : Plate :=
  ⟨P.a,P.b,T.b,T.a,P.u,X.b,T.u,X.a⟩
def other (P T : Plate) (X : Links) : Plate :=
  ⟨P.d,P.c,T.c,T.d,P.w,X.c,T.w,X.d⟩
def newLinks (P T : Plate) : Links := ⟨P.z,P.v,T.v,T.z⟩

theorem reverse_cell (x y : Tone) (e a b c f g h : Bool) (p q r s : Tone) :
    cell y x e ⟨b,a,c,q,p⟩ ⟨g,f,h,s,r⟩ =
    cell x y e ⟨a,b,c,p,q⟩ ⟨f,g,h,r,s⟩ :=
  cell_rev x y e ⟨a,b,c,p,q⟩ ⟨f,g,h,r,s⟩

theorem rot_eq (P T : Plate) (X : Links) :
    total P.rot T.rot X.rot = total P T X := by
  simp only [total,horizontal,transverse,Plate.rot,Links.rot]
  ac_rfl

theorem rev_eq (P T : Plate) (X : Links) :
    total P.rev T.rev X.rev = total P T X := by
  simp only [total,horizontal,transverse,Plate.rev,Links.rev]
  simp only [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm,
    reverse_cell,cell_comm]

theorem swap_eq (P T : Plate) (X : Links) :
    total T P X = total P T X := by
  simp only [total,horizontal,transverse]
  simp only [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm,
    reverse_cell,cell_comm]

theorem side_eq (P T : Plate) (X : Links) :
    total (side P T X) (other P T X) (newLinks P T) = total P T X := by
  simp only [total,horizontal,transverse,side,other,newLinks]
  simp only [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm,
    reverse_cell,cell_comm]

def bad (P T : Plate) (X : Links) : Prop :=
  legal P ∧ legal T ∧ matchesAt P T X ∧ total P T X < 216000000000

theorem okEdge_swap (a b : Tone) (e : Bool) : okEdge a b e = okEdge b a e := by
  simp only [okEdge,Bool.and_comm]

theorem bad_rot {P T : Plate} {X : Links} (h : bad P T X) : bad P.rot T.rot X.rot := by
  rw [bad,rot_eq]
  simp only [bad,legal,matchesAt,Plate.rot,Links.rot,
    Bool.and_assoc,Bool.and_comm,Bool.and_left_comm] at *
  exact h

theorem bad_rev {P T : Plate} {X : Links} (h : bad P T X) : bad P.rev T.rev X.rev := by
  rw [bad,rev_eq]
  simp only [bad,legal,matchesAt,Plate.rev,Links.rev,okEdge_swap,
    Bool.and_assoc,Bool.and_comm,Bool.and_left_comm] at *
  exact h

theorem bad_swap {P T : Plate} {X : Links} (h : bad P T X) : bad T P X := by
  simp only [bad,swap_eq T P X,legal,matchesAt,okEdge_swap,
    Bool.and_assoc,Bool.and_comm,Bool.and_left_comm] at *
  exact ⟨h.2.1,h.1,h.2.2⟩

theorem bad_side {P T : Plate} {X : Links} (h : bad P T X) :
    bad (side P T X) (other P T X) (newLinks P T) := by
  unfold bad at *
  rw [side_eq]
  simp only [legal,matchesAt,side,other,newLinks,okEdge_swap,
    Bool.and_assoc,Bool.and_comm,Bool.and_left_comm,Bool.and_eq_true] at *
  grind

#print axioms CubeSquare.Incidence.bad_rot
#print axioms CubeSquare.Incidence.bad_rev
#print axioms CubeSquare.Incidence.bad_swap
#print axioms CubeSquare.Incidence.bad_side
end
end CubeSquare.Incidence
