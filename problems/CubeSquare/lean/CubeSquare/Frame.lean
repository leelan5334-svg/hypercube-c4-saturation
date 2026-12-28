import CubeSquare.Faces
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Three disjoint coordinate sets with one-step covers, optionally perfect. -/
namespace CubeSquare
open SimpleGraph Finset
open scoped Classical
noncomputable section

abbrev Label := Fin 3
variable {d : ℕ}

def hit (P : Prop) : ℕ := if P then 1 else 0

@[simp] theorem hit_of {P : Prop} (h : P) : hit P = 1 := by simp [hit,h]
@[simp] theorem miss_of {P : Prop} (h : ¬P) : hit P = 0 := by simp [hit,h]

theorem hit_eq_card {α : Type} (s : Finset α) (P : α → Prop) :
    ∑ i ∈ s, hit (P i) = (s.filter P).card := by
  unfold hit
  rw [sum_boole,Nat.cast_id]

theorem hit_le {P Q : Prop} (h : P → Q) : hit P ≤ hit Q := by
  by_cases a : P
  · rw [hit_of a,hit_of (h a)]
  · rw [miss_of a]; exact Nat.zero_le _

theorem hit_sum {P : Prop} {n : ℕ} (h : P → 1 ≤ n) : hit P ≤ n := by
  by_cases a : P
  · rw [hit_of a]; exact h a
  · rw [miss_of a]; exact Nat.zero_le _

theorem sum_turn {M : Type} [AddCommMonoid M] (j : Fin d) (f : Vertex d → M) :
    ∑ x, f (turn x j) = ∑ x, f x := by
  let e := Function.Involutive.toPerm (fun x : Vertex d => turn x j) (fun x => turn_twice x j)
  exact Equiv.sum_comp e f

theorem total_edges {G : SimpleGraph (Vertex d)} (sub : G ≤ host d) :
    ∑ x, ∑ j, hit (Uses G x j) = 2 * Nat.card G.edgeSet := by
  simp_rw [hit_eq_card]
  exact sum_axes sub

structure Frame (d : ℕ) where
  block : Label → Finset (Fin d)
  disjoint : ∀ {a b j}, j ∈ block a → j ∈ block b → a = b
  mark : Label → Vertex d → Prop
  stable : ∀ {a : Label} {j : Fin d}, j ∉ block a → ∀ x, mark a (turn x j) ↔ mark a x
  cover : ∀ {a x}, ¬mark a x → ∃ j ∈ block a, mark a (turn x j)

namespace Frame
variable (B : Frame d) {a b : Label} {i j : Fin d} {x : Vertex d}

structure Perfect (B : Frame d) : Prop where
  exclude : ∀ {a j}, j ∈ B.block a → ∀ {x}, B.mark a x → ¬ B.mark a (turn x j)
  unique : ∀ {a x j k}, j ∈ B.block a → k ∈ B.block a →
    B.mark a (turn x j) → B.mark a (turn x k) → j = k

def Plain (x : Vertex d) := ∀ a, ¬B.mark a x
def Single (a : Label) (x : Vertex d) := B.mark a x ∧ ∀ b, B.mark b x → b=a
def Multi (x : Vertex d) := ∃ a b, a ≠ b ∧ B.mark a x ∧ B.mark b x
def extDirs (a : Label) := univ \ B.block a
def centers (a : Label) := ∑ x, hit (B.mark a x)
def pairs (a b : Label) := ∑ x, hit (B.mark a x ∧ B.mark b x)

theorem apart (m : i ∈ B.block a) (h : b ≠ a) : i ∉ B.block b :=
  fun n => h (B.disjoint n m)

theorem single_of (p : B.mark a x) (m : ¬B.Multi x) : B.Single a x :=
  ⟨p,fun b q => by by_contra ne; exact m ⟨b,a,ne,q,p⟩⟩

theorem single_turn (p : B.Plain x) (m : i ∈ B.block a) (q : B.mark a (turn x i)) :
    B.Single a (turn x i) := by
  refine ⟨q,fun b r => ?_⟩
  by_contra ne
  exact p b ((B.stable (B.apart m ne) x).mp r)

theorem ext_card (a : Label) : (B.extDirs a).card + (B.block a).card = d := by
  rw [extDirs,card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
  have h := (B.block a).card_le_univ
  rw [Fintype.card_fin] at h
  omega

variable (perfect : B.Perfect)
include perfect

theorem local_count (a : Label) (x : Vertex d) :
    hit (B.mark a x) + ∑ j ∈ B.block a, hit (B.mark a (turn x j)) = 1 := by
  rw [hit_eq_card]
  by_cases h : B.mark a x
  · rw [hit_of h,filter_eq_empty_iff.mpr (fun j hj => perfect.exclude hj h)]
    simp
  obtain ⟨j,hj,q⟩ := B.cover h
  rw [miss_of h,zero_add,card_eq_one]
  refine ⟨j,?_⟩
  ext k
  rw [mem_filter,mem_singleton]
  exact ⟨fun r => perfect.unique r.1 hj r.2 q,fun e => e.symm ▸ ⟨hj,q⟩⟩

theorem center_mass (a : Label) : ((B.block a).card+1)*B.centers a = 2^d := by
  have h := sum_congr (s₁:=univ) rfl (fun x _ => B.local_count perfect a x)
  rw [sum_add_distrib,sum_comm (s:=univ) (t:=B.block a)] at h
  have eq (j : Fin d) : ∑ x, hit (B.mark a (turn x j)) = B.centers a :=
    sum_turn j (fun x => hit (B.mark a x))
  simp_rw [eq] at h
  rw [sum_const,smul_eq_mul,sum_const,smul_eq_mul,mul_one,card_univ,card_vertices] at h
  rw [add_mul,one_mul,add_comm]
  exact h

theorem pair_mass (ne : a ≠ b) :
    ((B.block a).card+1)*B.pairs a b = B.centers b := by
  have loc (x : Vertex d) : hit (B.mark a x ∧ B.mark b x) +
      ∑ j ∈ B.block a, hit (B.mark a (turn x j) ∧ B.mark b (turn x j)) =
      hit (B.mark b x) := by
    have m (j : Fin d) (hj : j ∈ B.block a) : B.mark b (turn x j) ↔ B.mark b x :=
      B.stable (B.apart hj ne.symm) x
    rw [sum_congr (s₂:=B.block a) rfl (g:=fun j => hit (B.mark a (turn x j) ∧ B.mark b x))
        (fun j hj => by rw [m j hj])]
    by_cases h : B.mark b x
    · simpa [h] using B.local_count perfect a x
    · simp [h,hit]
  have h := sum_congr (s₁:=univ) rfl (fun x _ => loc x)
  rw [sum_add_distrib,sum_comm (s:=univ) (t:=B.block a)] at h
  have eq (j : Fin d) : ∑ x, hit (B.mark a (turn x j) ∧ B.mark b (turn x j)) = B.pairs a b :=
    sum_turn j (fun x => hit (B.mark a x ∧ B.mark b x))
  simp_rw [eq] at h
  rw [sum_const,smul_eq_mul] at h
  rw [add_mul,one_mul,add_comm]
  exact h

#print axioms CubeSquare.Frame.center_mass
#print axioms CubeSquare.Frame.pair_mass

end Frame
end
end CubeSquare
