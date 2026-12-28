import CubeSquare.Frame

/-! Perfect binary radius-one covers inside any three prescribed Hamming blocks. -/
namespace CubeSquare
open Finset
open scoped Classical
noncomputable section

namespace Binary

abbrev Word (k : ℕ) := Fin k → ZMod 2
abbrev Column (k : ℕ) := {w : Word k // w ≠ 0}

theorem col_card (k : ℕ) : Fintype.card (Column k) = 2^k-1 := by
  unfold Column
  rw [Fintype.card_subtype_compl (fun w : Word k => w=0)]
  simp [Word,ZMod.card]

theorem cancel {k : ℕ} (v : Word k) : v+v=0 := by
  ext i
  exact (show ∀ z : ZMod 2, z+z=0 by decide) (v i)

theorem cancel_iff {k : ℕ} (u v : Word k) : u+v=0 ↔ u=v :=
  ⟨fun h => add_right_cancel (h.trans (cancel v).symm), fun e => e ▸ cancel v⟩

variable {d : ℕ} {m : Label → ℕ}
abbrev Slots (m : Label → ℕ) := Σ a, Column (m a)

variable (e : Slots m ↪ Fin d)

def slot (a : Label) (u : Column (m a)) := e ⟨a,u⟩
theorem slot_inj (a : Label) : Function.Injective (slot e a) := by
  intro u v h
  exact eq_of_heq (Sigma.mk.inj (e.injective h)).2

def group (a : Label) : Finset (Fin d) := univ.image (slot e a)

theorem group_size (a : Label) : (group e a).card+1 = 2^(m a) := by
  rw [group,card_image_of_injective _ (slot_inj e a),card_univ,col_card]
  have h : 0 < 2^(m a) := Nat.pow_pos (by decide)
  omega

theorem apart {a b : Label} {j : Fin d} (ha : j ∈ group e a) (hb : j ∈ group e b) : a=b := by
  obtain ⟨u,_,rfl⟩ := mem_image.mp ha
  obtain ⟨v,_,h⟩ := mem_image.mp hb
  exact (Sigma.mk.inj (e.injective h)).1.symm

def check (a : Label) (x : Vertex d) : Word (m a) :=
  ∑ u : Column (m a), if x (slot e a u) then u.val else 0

theorem untouched {a : Label} {j : Fin d} (out : j ∉ group e a) (x : Vertex d) :
    check e a (turn x j) = check e a x := by
  refine sum_congr rfl fun u _ => ?_
  have ne : slot e a u ≠ j := fun h => out (mem_image.mpr ⟨u,mem_univ u,h⟩)
  rw [turn_other x ne]

theorem effect (a : Label) (x : Vertex d) (v : Column (m a)) :
    check e a (turn x (slot e a v)) = check e a x + v.val := by
  let takeBit (y : Vertex d) (u : Column (m a)) : Word (m a) :=
    if y (slot e a u) then u.val else 0
  let z := turn x (slot e a v)
  have rest : ∑ u ∈ univ.erase v, takeBit z u = ∑ u ∈ univ.erase v, takeBit x u := by
    refine sum_congr rfl fun u hu => ?_
    have ne := (slot_inj e a).ne (mem_erase.mp hu).1
    simp only [takeBit,z,turn_other _ ne]
  have bit : takeBit z v = takeBit x v + v.val := by
    unfold takeBit z
    rw [turn_self]
    cases x (slot e a v) <;> simp [cancel]
  change (∑ u, takeBit z u) = (∑ u, takeBit x u) + v.val
  rw [←sum_erase_add univ (takeBit z) (mem_univ v),←sum_erase_add univ (takeBit x) (mem_univ v),
      rest,bit,add_assoc]

def frame : Frame d where
  block := group e
  disjoint := apart e
  mark a x := check e a x=0
  stable := by
    intro a j out x
    rw [untouched e out]
  cover := by
    intro a x h
    let v : Column (m a) := ⟨check e a x,h⟩
    refine ⟨slot e a v,mem_image.mpr ⟨v,mem_univ v,rfl⟩,?_⟩
    rw [effect]
    exact cancel _

theorem perfect : (frame e).Perfect where
  exclude := by
    intro a j mem x h
    obtain ⟨v,_,rfl⟩ := mem_image.mp mem
    change check e a x = 0 at h
    change check e a (turn x (slot e a v)) ≠ 0
    rw [effect,h,zero_add]
    exact v.property
  unique := by
    intro a x i j hi hj mi mj
    obtain ⟨u,_,rfl⟩ := mem_image.mp hi
    obtain ⟨v,_,rfl⟩ := mem_image.mp hj
    change check e a (turn x (slot e a u))=0 at mi
    change check e a (turn x (slot e a v))=0 at mj
    rw [effect,cancel_iff] at mi mj
    exact congrArg (slot e a) (Subtype.ext (mi.symm.trans mj))

theorem exists_frame (m : Label → ℕ) (size : ∑ a, (2^(m a)-1) ≤ d) :
    ∃ B : Frame d, B.Perfect ∧ ∀ a, (B.block a).card+1=2^(m a) := by
  have bound : Fintype.card (Slots m) ≤ Fintype.card (Fin d) := by
    unfold Slots
    rw [Fintype.card_sigma,Fintype.card_fin]
    simp_rw [col_card]
    exact size
  obtain ⟨emb⟩ := Function.Embedding.nonempty_of_card_le bound
  exact ⟨frame emb, perfect emb, group_size emb⟩

#print axioms CubeSquare.Binary.effect
#print axioms CubeSquare.Binary.exists_frame
end Binary
end
end CubeSquare
