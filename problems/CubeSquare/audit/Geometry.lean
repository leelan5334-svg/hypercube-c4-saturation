import CubeSquare.Faces

/-! Structural checks for the localization step. The high set is arbitrary.
Only the absence of a low vertex with two high neighbours is assumed. -/
namespace CubeAudit
open CubeSquare Finset
open scoped Classical
noncomputable section
variable {d : ℕ}

def ClosedCorners (H : Vertex d → Prop) : Prop :=
  ∀ (x : Vertex d) (i j : Fin d), ¬H x → H (turn x i) → H (turn x j) → i = j

inductive Walk (H : Vertex d → Prop) (x : Vertex d) : Vertex d → Prop where
  | start : H x → Walk H x x
  | next {y : Vertex d} (w : Walk H x y) (i : Fin d) (h : H (turn y i)) :
    Walk H x (turn y i)

variable {H : Vertex d → Prop} {x y : Vertex d} {i j : Fin d}

theorem corner (ok : ClosedCorners H) (a : H x) (b : H (turn x i)) (c : H (turn x j)) :
    H (turn (turn x i) j) := by
  by_contra no
  have r : H (turn (turn (turn x i) j) j) := by simpa using b
  have s : H (turn (turn (turn x i) j) i) := by
    rw [turn_comm x i j,turn_twice]
    exact c
  have ij := ok _ _ _ no s r
  subst j
  simp [a] at no

theorem same_directions (ok : ClosedCorners H) (a : H x) (b : H (turn x i)) :
    H (turn (turn x i) j) ↔ H (turn x j) := by
  refine ⟨fun v => ?_,corner ok a b⟩
  have r : H (turn (turn x i) i) := by simpa
  simpa using corner ok b r v

theorem component (ok : ClosedCorners H) (w : Walk H x y) :
    H y ∧ (∀ j, H (turn y j) ↔ H (turn x j)) ∧
    (∀ j, ¬H (turn x j) → y j = x j) := by
  induction w with
  | start h => exact ⟨h, fun _ => Iff.rfl,fun _ _ => rfl⟩
  | @next y _ i h ih =>
    refine ⟨h,fun j => (same_directions ok ih.1 h).trans (ih.2.1 j),fun j hj => ?_⟩
    have ne : j ≠ i := by
      intro eq
      subst j
      exact hj ((ih.2.1 i).mp h)
    exact (turn_other y ne).trans (ih.2.2 j hj)

def toggled (x : Vertex d) (S : Finset (Fin d)) : Vertex d :=
  fun j => if j ∈ S then !(x j) else x j

theorem fill (ok : ClosedCorners H) (a : H x) (S : Finset (Fin d))
    (h : ∀ i ∈ S, H (turn x i)) : Walk H x (toggled x S) := by
  induction S using Finset.induction_on with
  | empty =>
    have e : toggled x ∅ = x := by funext i; simp [toggled]
    rw [e]; exact Walk.start a
  | @insert i S off ih =>
    have w := ih fun j hj => h j (mem_insert_of_mem hj)
    have e : toggled x (insert i S) = turn (toggled x S) i := by
      funext j
      by_cases same : j=i
      · subst j; simp [toggled,turn,off]
      · simp [toggled,turn,same]
    rw [e]
    exact Walk.next w i (((component ok w).2.1 i).mpr (h i (mem_insert_self i S)))

theorem exact_component (ok : ClosedCorners H) (a : H x) :
    Walk H x y ↔ ∀ j, ¬H (turn x j) → y j = x j := by
  refine ⟨fun w => (component ok w).2.2,fun h => ?_⟩
  let S := univ.filter fun i => y i ≠ x i
  have allowed : ∀ i ∈ S, H (turn x i) := by
    intro i hi
    by_contra hn
    exact (mem_filter.mp hi).2 (h i hn)
  have e : toggled x S = y := by
    funext i
    simp only [toggled,S,mem_filter,mem_univ,true_and]
    cases a : x i <;> cases b : y i <;> decide
  rw [← e]
  exact fill ok a S allowed

#print axioms CubeAudit.corner
#print axioms CubeAudit.same_directions
#print axioms CubeAudit.component
#print axioms CubeAudit.fill
#print axioms CubeAudit.exact_component
end
end CubeAudit
