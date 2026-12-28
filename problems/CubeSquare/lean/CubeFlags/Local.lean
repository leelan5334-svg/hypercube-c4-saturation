import CubeFlags.Table

/-! The three four-tuples are the families of parallel edges of a 3-cube.
Coordinates cyclically permute, so that the next and previous axes
play the roles of the first and second offset, respectively. -/
namespace CubeSquare.Flags

structure Quad where
  o : Bool
  u : Bool
  v : Bool
  w : Bool

def cell (root a b c p q e f g r s : Bool) : ℤ :=
  if root then floorCost (localTag a b c p q) (localTag e f g r s)
  else absent a b c e f g

def strip (A B C : Quad) : ℤ :=
  cell A.o B.o B.v A.u C.v C.w C.o C.u A.v B.u B.w +
  cell A.u B.o B.v A.o C.o C.u C.v C.w A.w B.u B.w +
  cell A.v B.u B.w A.w C.v C.w C.o C.u A.o B.o B.v +
  cell A.w B.u B.w A.v C.o C.u C.v C.w A.u B.o B.v

def clear (A B : Quad) : Bool :=
  !(A.o && A.u && B.o && B.v) && !(A.v && A.w && B.u && B.w)

def valid (A B C : Quad) := clear A B && clear B C && clear C A

def checkCube (A B C : Quad) : Bool :=
  !(valid A B C) || decide (0 ≤ strip A B C + strip B C A + strip C A B)

def each (f : Quad → Bool) : Bool :=
  f ⟨false,false,false,false⟩ && f ⟨false,false,false,true⟩ &&
  f ⟨false,false,true,false⟩ && f ⟨false,false,true,true⟩ &&
  f ⟨false,true,false,false⟩ && f ⟨false,true,false,true⟩ &&
  f ⟨false,true,true,false⟩ && f ⟨false,true,true,true⟩ &&
  f ⟨true,false,false,false⟩ && f ⟨true,false,false,true⟩ &&
  f ⟨true,false,true,false⟩ && f ⟨true,false,true,true⟩ &&
  f ⟨true,true,false,false⟩ && f ⟨true,true,false,true⟩ &&
  f ⟨true,true,true,false⟩ && f ⟨true,true,true,true⟩

theorem each_get {f : Quad → Bool} (h : each f = true) (A : Quad) : f A = true := by
  simp only [each,Bool.and_eq_true] at h
  obtain ⟨a,b,c,d⟩ := A
  cases a <;> cases b <;> cases c <;> cases d <;> tauto

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem all_cubes : (each fun A => each fun B => each fun C => checkCube A B C) = true := by
  decide +kernel

theorem local_nonnegative (A B C : Quad) (h : valid A B C) :
    0 ≤ strip A B C + strip B C A + strip C A B := by
  have ok := each_get (each_get (each_get all_cubes A) B) C
  simpa [checkCube,h] using ok

#print axioms CubeSquare.Flags.all_cubes
#print axioms CubeSquare.Flags.local_nonnegative
end CubeSquare.Flags
