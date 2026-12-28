import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! An integer quadratic certificate. No search or external arithmetic
is needed to check the identities in this file. -/
namespace CubeSquare.Flags

inductive Tag
  | A | L | R | l | r | P | M | W
  deriving DecidableEq, Repr

def flag (a b c w : Bool) : Tag :=
  if w then .W else if a then
    (if b then .A else if c then .L else .l)
  else if b then (if c then .R else .r)
  else if c then .P else .M

def left : Tag → ℤ
  | .A => 1
  | .L => 1
  | .R => 0
  | .l => 1
  | .r => 0
  | .P => 0
  | .M => 0
  | .W => 0

def right : Tag → ℤ
  | .A => 1
  | .L => 0
  | .R => 1
  | .l => 0
  | .r => 1
  | .P => 0
  | .M => 0
  | .W => 0

def used : Tag → ℤ
  | .A => 0
  | .L => 0
  | .R => 0
  | .l => 0
  | .r => 0
  | .P => 0
  | .M => 0
  | .W => 1

def v0 : Tag → ℤ
  | .A => 0
  | .L => -6
  | .R => -6
  | .l => 16
  | .r => 16
  | .P => 0
  | .M => 1
  | .W => 0

def v1 : Tag → ℤ
  | .A => 0
  | .L => -60
  | .R => 60
  | .l => 100
  | .r => -100
  | .P => 0
  | .M => 0
  | .W => 0

def v2 : Tag → ℤ
  | .A => 12
  | .L => -121
  | .R => -121
  | .l => -45
  | .r => -45
  | .P => 0
  | .M => -18
  | .W => 124

def v3 : Tag → ℤ
  | .A => -139
  | .L => 6
  | .R => 6
  | .l => -5
  | .r => -5
  | .P => 0
  | .M => 238
  | .W => 55

def H : Tag → Tag → ℤ
  | .A, .A => -51769
  | .A, .L => -3378
  | .A, .R => -3378
  | .A, .l => -5819
  | .A, .r => -5819
  | .A, .P => 20976
  | .A, .M => 54274
  | .A, .W => -17667
  | .L, .A => -3378
  | .L, .L => -5977
  | .L, .R => 9863
  | .L, .l => 13017
  | .L, .r => 9657
  | .L, .P => 38976
  | .L, .M => 35376
  | .L, .W => 8850
  | .R, .A => -3378
  | .R, .L => 9863
  | .R, .R => -5977
  | .R, .l => 9657
  | .R, .r => 13017
  | .R, .P => 38976
  | .R, .M => 35376
  | .R, .W => 8850
  | .l, .A => -5819
  | .l, .L => 13017
  | .l, .R => 9657
  | .l, .l => 30
  | .l, .r => 28670
  | .l, .P => 38976
  | .l, .M => 39340
  | .l, .W => 31
  | .r, .A => -5819
  | .r, .L => 9657
  | .r, .R => 13017
  | .r, .l => 28670
  | .r, .r => 30
  | .r, .P => 38976
  | .r, .M => 39340
  | .r, .W => 31
  | .P, .A => 20976
  | .P, .L => 38976
  | .P, .R => 38976
  | .P, .l => 38976
  | .P, .r => 38976
  | .P, .P => 56976
  | .P, .M => 56976
  | .P, .W => 12176
  | .M, .A => 54274
  | .M, .L => 35376
  | .M, .R => 35376
  | .M, .l => 39340
  | .M, .r => 39340
  | .M, .P => 56976
  | .M, .M => 7
  | .M, .W => 1318
  | .W, .A => -17667
  | .W, .L => 8850
  | .W, .R => 8850
  | .W, .l => 31
  | .W, .r => 31
  | .W, .P => 12176
  | .W, .M => 1318
  | .W, .W => 175

def base (x y : Tag) : ℤ :=
  56976 - 18000*(left x+right x+left y+right y) -
    8640*(left x*left y+right x*right y) -
    44800*(used x+used y) + 51200*used x*used y

theorem gram (x y : Tag) :
    H x y = base x y - v0 x*v0 y - v1 x*v1 y - v2 x*v2 y - v3 x*v3 y := by
  cases x <;> cases y <;> decide

theorem H_symm (x y : Tag) : H x y = H y x := by
  cases x <;> cases y <;> decide

theorem H_min (x y : Tag) : -60000 ≤ H x y := by
  cases x <;> cases y <;> decide

def z (a b c : Bool) : ℤ :=
  if c && a then (if b then -1 else 4) else 0

def absent (a b c f g h : Bool) : ℤ :=
  -1440*(z a b c*z f g h + z b a c*z g f h)

theorem absent_lower (a b c : Bool) :
    -23040*(if c then 1 else 0) ≤ absent a b c a b c := by
  cases a <;> cases b <;> cases c <;> decide

/-- A W flag is permitted only when both translated endpoints are isolated.
If it is permitted, the label M is also possible. -/
def floorCost (x y : Tag) : ℤ :=
  if (x=.M ∨ x=.W) ∧ (y=.M ∨ y=.W) then 7 else H x y

def relax (x : Tag) (w : Bool) : Tag := if x=.W ∧ !w then .M else x

theorem floor_le (x y : Tag) (w v : Bool) :
    floorCost x y ≤ H (relax x w) (relax y v) := by
  cases x <;> cases y <;> cases w <;> cases v <;> decide

def possible (a b c p q : Bool) := !(a || b || c || p || q)
def localTag (a b c p q : Bool) := flag a b c (possible a b c p q)

theorem relax_local (a b c p q w : Bool) (ok : w → possible a b c p q) :
    relax (localTag a b c p q) w = flag a b c w := by
  by_cases h : w=true
  · have al := ok h
    simp [h,localTag,al,relax,flag]
  · have r : w=false := by simpa using h
    subst w
    cases a <;> cases b <;> cases c <;> cases p <;> cases q <;> decide

#print axioms CubeSquare.Flags.gram
#print axioms CubeSquare.Flags.floor_le
end CubeSquare.Flags
