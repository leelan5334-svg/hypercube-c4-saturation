import CubeSquare.Frame

/-! Opposite edges of a two-face have opposite phases. -/
namespace CubeSquare
open Finset
open scoped Classical
noncomputable section
variable {d : ℕ} {j k : Fin d} {x : Vertex d}

def digit (b : Bool) : ZMod 2 := if b then 1 else 0

def phase (x : Vertex d) (j : Fin d) : ZMod 2 :=
  ∑ i ∈ univ.erase j, digit (x i)

@[simp] theorem phase_self (x : Vertex d) (j : Fin d) :
    phase (turn x j) j = phase x j := by
  unfold phase
  exact sum_congr rfl fun i hi => by rw [turn_other x (mem_erase.mp hi).1]

theorem phase_change (x : Vertex d) (h : k ≠ j) :
    phase (turn x k) j = phase x j + 1 := by
  let S := univ.erase j
  have hk : k ∈ S := mem_erase.mpr ⟨h,mem_univ _⟩
  have eq : ∑ i ∈ S.erase k, digit (turn x k i) = ∑ i ∈ S.erase k, digit (x i) :=
    sum_congr rfl fun i hi => by rw [turn_other x (mem_erase.mp hi).1]
  have bit : ∀ b : Bool, digit (!b) = digit b + 1 := by decide
  unfold phase
  rw [←sum_erase_add S (fun i => digit (turn x k i)) hk,
      ←sum_erase_add S (fun i => digit (x i)) hk,eq,turn_self,bit,add_assoc]

theorem phase_ne (x : Vertex d) (h : k ≠ j) : phase (turn x k) j ≠ phase x j := by
  rw [phase_change x h]
  exact (show ∀ z : ZMod 2, z+1≠z by decide) _

theorem phase_swap {s : ZMod 2} (h : k ≠ j) (off : phase x j ≠ s) :
    phase (turn x k) j = s := by
  rw [phase_change x h]
  exact (show ∀ a b : ZMod 2, a ≠ b → a+1=b by decide) _ _ off

namespace Frame
variable (B : Frame d)

structure Painting (B : Frame d) where
  tune : Fin d → Label → ZMod 2
  both : ∀ (j : Fin d) (z : ZMod 2), ∃ a, j ∉ B.block a ∧ tune j a = z

theorem painting_exists : Nonempty B.Painting := by
  have forb (j : Fin d) : ∃ a : Label, ∀ b, j ∈ B.block b → b=a := by
    by_cases h : ∃ a, j ∈ B.block a
    · obtain ⟨a,ha⟩ := h
      exact ⟨a,fun _ hb => B.disjoint hb ha⟩
    exact ⟨0,fun b hb => (h ⟨b,hb⟩).elim⟩
  choose owner ho using forb
  let code (a b : Label) : ZMod 2 := if b=a+1 then 0 else 1
  have good : ∀ (a : Label) (z : ZMod 2), ∃ b, b ≠ a ∧ code a b=z := by
    unfold code
    decide
  refine ⟨fun j => code (owner j),?_⟩
  intro j z
  obtain ⟨a,ne,e⟩ := good (owner j) z
  exact ⟨a,fun hj => ne (ho j a hj),e⟩

variable {B} (T : B.Painting) {a : Label}
namespace Painting

def Active (a : Label) (x : Vertex d) (j : Fin d) : Prop :=
  j ∉ B.block a ∧ B.mark a x ∧ phase x j = T.tune j a

theorem active_half (outside : 2 ≤ (B.extDirs a).card) (j : Fin d) (hj : j ∉ B.block a) :
    2 * ∑ x, hit (T.Active a x j) = B.centers a := by
  obtain ⟨k,hk⟩ : ∃ k ∈ B.extDirs a, k≠j := by
    by_contra! h
    have le : (B.extDirs a).card ≤ 1 := card_le_one.mpr
      (fun u hu v hv => (h u hu).trans (h v hv).symm)
    omega
  have ext := (mem_sdiff.mp hk.1).2
  have pair (x : Vertex d) :
      hit (T.Active a (turn x k) j) + hit (T.Active a x j) = hit (B.mark a x) := by
    unfold Active
    rw [B.stable ext]
    by_cases h : phase x j=T.tune j a
    · have off : phase (turn x k) j ≠ T.tune j a := by rw [←h]; exact phase_ne x hk.2
      simp [off,h,hj]
    · have on := phase_swap hk.2 h
      simp [on,h,hj]
  have s := sum_congr (s₁:=univ) rfl (fun x _ => pair x)
  rw [sum_add_distrib,sum_turn k (fun x => hit (T.Active a x j)),←two_mul] at s
  exact s

theorem active_count (outside : 2 ≤ (B.extDirs a).card) :
    2 * ∑ x, ∑ j, hit (T.Active a x j) = (B.extDirs a).card * B.centers a := by
  rw [sum_comm, mul_sum]
  have cut (j : Fin d) : 2 * ∑ x, hit (T.Active a x j) =
      if j ∈ B.extDirs a then B.centers a else 0 := by
    by_cases h : j ∈ B.block a
    · simp [Active,h,extDirs,hit]
    · simpa [extDirs,h] using T.active_half outside j h
  simp_rw [cut]
  rw [←sum_filter]
  simp

#print axioms CubeSquare.Frame.painting_exists
#print axioms CubeSquare.Frame.Painting.active_count

end Painting
end Frame
end
end CubeSquare
