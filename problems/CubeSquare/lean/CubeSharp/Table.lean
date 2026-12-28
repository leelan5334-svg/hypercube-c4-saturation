import CubeFlags.Answer

/-! Integer certificate at scale 1530². The fourth square supplies a
correction when a middle edge serves more than 9d/20 directions. -/
namespace CubeSquare.Sharp
open CubeSquare.Flags (Tag left right used relax)
def v0 : Tag → ℤ
  | .A => 212
  | .L => -205
  | .R => -205
  | .l => 178
  | .r => 178
  | .P => 0
  | .M => 126
  | .W => 0

def v1 : Tag → ℤ
  | .A => -937
  | .L => 445
  | .R => 445
  | .l => -72
  | .r => -72
  | .P => 0
  | .M => 3202
  | .W => 0

def v2 : Tag → ℤ
  | .A => 0
  | .L => -892
  | .R => 892
  | .l => 1137
  | .r => -1137
  | .P => 0
  | .M => 0
  | .W => 0

def v3 : Tag → ℤ
  | .A => -877
  | .L => -1958
  | .R => -1958
  | .l => -1270
  | .r => -1270
  | .P => -306
  | .M => -288
  | .W => 2580

def H : Tag → Tag → ℤ
  | .A, .A => -6160560
  | .A, .L => -848384
  | .A, .R => -848384
  | .A, .l => -810633
  | .A, .r => -810633
  | .A, .P => 5016870
  | .A, .M => 8006218
  | .A, .W => -3549708
  | .L, .A => -848384
  | .L, .L => -1925146
  | .L, .R => 2007082
  | .L, .l => 1540406
  | .L, .r => 1852898
  | .L, .P => 7222059
  | .L, .M => 5858243
  | .L, .W => 1775247
  | .R, .A => -848384
  | .R, .L => 2007082
  | .R, .R => -1925146
  | .R, .l => 1852898
  | .R, .r => 1540406
  | .R, .P => 7222059
  | .R, .M => 5858243
  | .R, .W => 1775247
  | .l, .A => -810633
  | .l, .L => 1540406
  | .l, .R => 1852898
  | .l, .l => 1795
  | .l, .r => 4928233
  | .l, .P => 7432587
  | .l, .M => 7663563
  | .l, .W => 207
  | .r, .A => -810633
  | .r, .L => 1852898
  | .r, .R => 1540406
  | .r, .l => 4928233
  | .r, .r => 1795
  | .r, .P => 7432587
  | .r, .M => 7663563
  | .r, .W => 207
  | .P, .A => 5016870
  | .P, .L => 7222059
  | .P, .R => 7222059
  | .P, .l => 7432587
  | .P, .r => 7432587
  | .P, .P => 10263546
  | .P, .M => 10269054
  | .P, .W => 49062
  | .M, .A => 8006218
  | .M, .L => 5858243
  | .M, .R => 5858243
  | .M, .l => 7663563
  | .M, .r => 7663563
  | .M, .P => 10269054
  | .M, .M => 5558
  | .M, .W => 2622
  | .W, .A => -3549708
  | .W, .L => 1775247
  | .W, .R => 1775247
  | .W, .l => 207
  | .W, .r => 207
  | .W, .P => 49062
  | .W, .M => 2622
  | .W, .W => 1582

def base (x y : Tag) : ℤ :=
  10357182 - 2535975*(left x+right x+left y+right y) -
    2340900*(left x*left y+right x*right y) -
    11097600*(used x+used y) + 18496000*used x*used y

theorem gram (x y : Tag) :
    H x y = base x y - v0 x*v0 y - v1 x*v1 y - v2 x*v2 y - v3 x*v3 y := by
  cases x <;> cases y <;> decide

theorem H_symm (x y : Tag) : H x y = H y x := by
  cases x <;> cases y <;> decide

theorem H_min (x y : Tag) : -6200000 ≤ H x y := by
  cases x <;> cases y <;> decide

def z (a b c : Bool) : ℤ :=
  if c && a then (if b then -1 else 5) else 0

def absent (a b c f g h : Bool) : ℤ :=
  -154031*(z a b c*z f g h + z b a c*z g f h)

theorem absent_lower (a b c : Bool) :
    -3916800*(if c then 1 else 0) ≤ absent a b c a b c := by
  cases a <;> cases b <;> cases c <;> decide

/-- A W flag is permitted only when both translated endpoints are isolated.
If it is permitted, the label M is also possible. -/
def floorCost (x y : Tag) : ℤ :=
  if (x=.M ∨ x=.W) ∧ (y=.M ∨ y=.W) then 1582 else H x y

theorem floor_le (x y : Tag) (w v : Bool) :
    floorCost x y ≤ H (relax x w) (relax y v) := by
  cases x <;> cases y <;> cases w <;> cases v <;> decide

theorem tail_component (x : Tag) : 4590*used x - 2040 ≤ v3 x := by
  cases x <;> decide

#print axioms CubeSquare.Sharp.gram
#print axioms CubeSquare.Sharp.floor_le
#print axioms CubeSquare.Sharp.tail_component
end CubeSquare.Sharp
