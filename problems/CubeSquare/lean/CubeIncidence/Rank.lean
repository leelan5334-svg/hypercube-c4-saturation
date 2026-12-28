import CubeIncidence.Symmetry

/-! Choose a least first face of a hypothetical negative example. -/
namespace CubeSquare.Incidence
open Tone
noncomputable section

def rank (P : Plate) : ℕ :=
  8192 - (1296*(P.u.toNat+P.v.toNat+P.w.toNat+P.z.toNat)+
    81*(P.u.toNat+2*P.v.toNat+4*P.w.toNat+8*P.z.toNat)+
    ncol P.a + 3*ncol P.b + 9*ncol P.c + 27*ncol P.d)

def before4 (i : ℕ) (P : Plate) : Bool :=
  Nat.ble i (rank P) && Nat.ble i (rank P.rot) &&
  Nat.ble i (rank P.rot.rot) && Nat.ble i (rank P.rot.rot.rot)

def first (i : ℕ) (P : Plate) := before4 i P && before4 i P.rev

def rim (i : ℕ) (P T : Plate) (X : Links) : Bool :=
  Nat.ble i (rank (side P T X)) &&
  Nat.ble i (rank (side P.rot T.rot X.rot)) &&
  Nat.ble i (rank (side P.rot.rot T.rot.rot X.rot.rot)) &&
  Nat.ble i (rank (side P.rot.rot.rot T.rot.rot.rot X.rot.rot.rot))

def test (P : Plate) : Bool :=
  !(legal P && first (rank P) P) || allPlates fun T =>
    !first (rank P) T || allLinks fun X =>
    !(matchesAt P T X && rim (rank P) P T X) || decide (216000000000 ≤ total P T X)

def batch (a b c d : Tone) : Bool :=
  allB fun u => allB fun v => allB fun w => allB fun z =>
    test ⟨a,b,c,d,u,v,w,z⟩

theorem sufficient (checked : ∀ a b c d, batch a b c d = true)
    (P T : Plate) (X : Links) (p : legal P) (t : legal T) (x : matchesAt P T X) :
    216000000000 ≤ total P T X := by
  classical
  by_contra! fail
  have ex : ∃ n, ∃ P T X, rank P = n ∧ bad P T X :=
    ⟨_,P,T,X,rfl,p,t,x,fail⟩
  let i := Nat.find ex
  have small {F G : Plate} {Y : Links} (h : bad F G Y) : i ≤ rank F :=
    Nat.find_min' ex ⟨F,G,Y,rfl,h⟩
  have four {F G : Plate} {Y : Links} (h : bad F G Y) : before4 i F := by
    simp only [before4,Bool.and_eq_true,Nat.ble_eq]
    exact ⟨⟨⟨small h,small (bad_rot h)⟩,small (bad_rot (bad_rot h))⟩,
      small (bad_rot (bad_rot (bad_rot h)))⟩
  obtain ⟨F,G,Y,key,h⟩ := Nat.find_spec ex
  change rank F = i at key
  have lead : first (rank F) F := by
    rw [key,first,Bool.and_eq_true]
    exact ⟨four h,four (bad_rev h)⟩
  have rest : first (rank F) G := by
    rw [key,first,Bool.and_eq_true]
    exact ⟨four (bad_swap h),four (bad_rev (bad_swap h))⟩
  have sides : rim (rank F) F G Y := by
    simp only [key,rim,Bool.and_eq_true,Nat.ble_eq]
    exact ⟨⟨⟨small (bad_side h),small (bad_side (bad_rot h))⟩,
      small (bad_side (bad_rot (bad_rot h)))⟩,small (bad_side (bad_rot (bad_rot (bad_rot h))))⟩
  have b : test F := getB (getB (getB (getB (checked F.a F.b F.c F.d) F.u) F.v) F.w) F.z
  unfold test at b
  simp only [h.1,lead,Bool.and_self,Bool.not_true,Bool.false_or] at b
  have c := plate_get b G h.2.1
  simp only [rest,Bool.not_true,Bool.false_or] at c
  have bound := links_get c Y
  have l : 216000000000 ≤ total F G Y := by simpa [h.2.2.1,sides] using bound
  exact h.2.2.2.not_ge l

#print axioms CubeSquare.Incidence.sufficient
end
end CubeSquare.Incidence
