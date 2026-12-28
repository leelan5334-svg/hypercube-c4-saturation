import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Local states and scores for the coloured projection proof.
A tone at one end is inactive, active with at most two available
directions, or active with at least three. -/
namespace CubeSquare.Incidence

inductive Tone where
  | grey | red | blue
  deriving DecidableEq, Repr

open Tone

def live : Tone → Bool
  | grey => false
  | _ => true

def ncol : Tone → ℕ
  | grey => 0
  | red => 1
  | blue => 2

structure Wing where
  a : Bool
  b : Bool
  o : Bool
  y : Tone
  z : Tone
  deriving Repr

def Wing.rev (p : Wing) : Wing := ⟨p.b,p.a,p.o,p.z,p.y⟩

@[simp] theorem Wing.rev_rev (p : Wing) : p.rev.rev = p := rfl

def Wing.hole (p : Wing) : Bool := !live p.y && !live p.z
@[simp] theorem Wing.rev_hole (p : Wing) : p.rev.hole = p.hole := by
  simp [Wing.hole,Wing.rev,Bool.and_comm]

def Wing.key (p : Wing) : ℕ :=
  p.a.toNat + 2*p.b.toNat + 4*p.o.toNat + 8*ncol p.y + 24*ncol p.z

structure Vec where
  s0 : ℤ
  s1 : ℤ
  s2 : ℤ
  s3 : ℤ
  s4 : ℤ
  s5 : ℤ
  s6 : ℤ
  s7 : ℤ
  s8 : ℤ
  s9 : ℤ
  s10 : ℤ
  s11 : ℤ
  s12 : ℤ
  s13 : ℤ

def zero : Vec := ⟨0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩

def dot (v w : Vec) : ℤ :=
  v.s0*w.s0 +
  v.s1*w.s1 +
  v.s2*w.s2 +
  v.s3*w.s3 +
  v.s4*w.s4 +
  v.s5*w.s5 +
  v.s6*w.s6 +
  v.s7*w.s7 +
  v.s8*w.s8 +
  v.s9*w.s9 +
  v.s10*w.s10 +
  v.s11*w.s11 +
  v.s12*w.s12 +
  v.s13*w.s13

theorem dot_comm (v w : Vec) : dot v w = dot w v := by
  unfold dot
  simp only [mul_comm]

def weight : Tone → Bool → ℤ
  | grey, _ => 0
  | red, false => 1467000000
  | red, true => 333000000
  | blue, false => 558000000
  | blue, true => 1584000000

def raw (p q : Bool) : ℤ :=
  2850000000 - 2800000000*((p.toNat:ℤ)+q.toNat) + 3200000000*p.toNat*q.toNat

def base (x : Tone) (e : Bool) (p q : Wing) : ℤ :=
  weight x e + if e then raw p.hole q.hole - 3645602820 else 0

theorem base_comm (x : Tone) (e : Bool) (p q : Wing) : base x e p q = base x e q p := by
  have eq : raw p.hole q.hole = raw q.hole p.hole := by unfold raw; ring
  simp only [base,eq]

def allT (f : Tone → Bool) : Bool := f grey && f red && f blue

theorem getT {f : Tone → Bool} (h : allT f = true) (u : Tone) : f u := by
  simp only [allT,Bool.and_eq_true] at h
  cases u <;> tauto

def allB (f : Bool → Bool) : Bool := f false && f true
theorem getB {f : Bool → Bool} (h : allB f = true) (u : Bool) : f u := by
  simp only [allB,Bool.and_eq_true] at h
  cases u <;> tauto

def allW (f : Wing → Bool) : Bool :=
  allB fun a => allB fun b => allB fun c => allT fun y => allT fun z => f ⟨a,b,c,y,z⟩

theorem getW {f : Wing → Bool} (h : allW f = true) (u : Wing) : f u := by
  exact getT (getT (getB (getB (getB h u.a) u.b) u.o) u.y) u.z

end CubeSquare.Incidence
