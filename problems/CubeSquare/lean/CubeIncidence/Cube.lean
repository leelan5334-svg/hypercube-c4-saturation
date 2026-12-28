import CubeIncidence.Tables

/-! A three-face is encoded by the cyclic lists of vertices and edges
on its two parallel four-cycles and the four transverse edges. -/
namespace CubeSquare.Incidence
open Tone
noncomputable section

structure Plate where
  a : Tone
  b : Tone
  c : Tone
  d : Tone
  u : Bool
  v : Bool
  w : Bool
  z : Bool

structure Links where
  a : Bool
  b : Bool
  c : Bool
  d : Bool

def okEdge (x y : Tone) (e : Bool) : Bool := !e || (live x && live y)

def legal (P : Plate) : Bool :=
  !(P.u && P.v && P.w && P.z) && okEdge P.a P.b P.u && okEdge P.b P.c P.v &&
  okEdge P.c P.d P.w && okEdge P.d P.a P.z

def matchesAt (P T : Plate) (X : Links) : Bool :=
  okEdge P.a T.a X.a && okEdge P.b T.b X.b && okEdge P.c T.c X.c && okEdge P.d T.d X.d &&
  !(P.u && T.u && X.a && X.b) && !(P.v && T.v && X.b && X.c) &&
  !(P.w && T.w && X.c && X.d) && !(P.z && T.z && X.d && X.a)

def horizontal (P T : Plate) (X : Links) : ℕ :=
  cell P.a P.b P.u ⟨P.z,P.v,P.w,P.d,P.c⟩ ⟨X.a,X.b,T.u,T.a,T.b⟩ +
  cell P.b P.c P.v ⟨P.u,P.w,P.z,P.a,P.d⟩ ⟨X.b,X.c,T.v,T.b,T.c⟩ +
  cell P.c P.d P.w ⟨P.v,P.z,P.u,P.b,P.a⟩ ⟨X.c,X.d,T.w,T.c,T.d⟩ +
  cell P.d P.a P.z ⟨P.w,P.u,P.v,P.c,P.b⟩ ⟨X.d,X.a,T.z,T.d,T.a⟩

def transverse (P T : Plate) (X : Links) : ℕ :=
  cell P.a T.a X.a ⟨P.z,T.z,X.d,P.d,T.d⟩ ⟨P.u,T.u,X.b,P.b,T.b⟩ +
  cell P.b T.b X.b ⟨P.u,T.u,X.a,P.a,T.a⟩ ⟨P.v,T.v,X.c,P.c,T.c⟩ +
  cell P.c T.c X.c ⟨P.v,T.v,X.b,P.b,T.b⟩ ⟨P.w,T.w,X.d,P.d,T.d⟩ +
  cell P.d T.d X.d ⟨P.w,T.w,X.c,P.c,T.c⟩ ⟨P.z,T.z,X.a,P.a,T.a⟩

def total (P T : Plate) (X : Links) :=
  horizontal P T X + horizontal T P X + transverse P T X

def allLinks (f : Links → Bool) :=
  allB fun a => allB fun b => allB fun c => allB fun d => f ⟨a,b,c,d⟩

def allPlates (f : Plate → Bool) :=
  allT fun a => allT fun b => allT fun c => allT fun d =>
  allB fun u => allB fun v => allB fun w => allB fun z =>
  let P : Plate := ⟨a,b,c,d,u,v,w,z⟩
  !legal P || f P

def fullTest (P : Plate) : Bool :=
  allPlates fun T => allLinks fun X => !matchesAt P T X || decide (216000000000 ≤ total P T X)

theorem links_get {f : Links → Bool} (h : allLinks f) (X : Links) : f X :=
  getB (getB (getB (getB h X.a) X.b) X.c) X.d

theorem plate_get {f : Plate → Bool} (h : allPlates f) (P : Plate) (ok : legal P) : f P := by
  have a := getT (getT (getT (getT h P.a) P.b) P.c) P.d
  have u := getB (getB (getB (getB a P.u) P.v) P.w) P.z
  change (!legal P || f P) = true at u
  simpa [ok] using u

end
end CubeSquare.Incidence
