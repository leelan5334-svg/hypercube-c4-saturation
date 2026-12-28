import CubeSquare.Seed

/-! Corners of added edges and a pointwise estimate for perfect covers. -/
namespace CubeSquare.Frame
open SimpleGraph Finset
open scoped Classical
noncomputable section
variable {d : ℕ} {B : Frame d} {i j : Fin d} {a b : Label} {x : Vertex d}

def boundary (B : Frame d) (a : Label) (x : Vertex d) : Finset (Fin d) :=
  (univ.erase a).biUnion fun b => (B.block b).filter fun j => B.mark b (turn x j)

theorem boundary_le (B : Frame d) (perf : B.Perfect) (a : Label) (x : Vertex d) :
    (B.boundary a x).card ≤ 2 := by
  unfold boundary
  apply card_biUnion_le.trans
  calc
    _ ≤ ∑ _b ∈ (univ.erase a), 1 := by
      refine sum_le_sum fun b _ => ?_
      exact card_le_one.mpr fun i hi j hj => perf.unique (mem_filter.mp hi).1
        (mem_filter.mp hj).1 (mem_filter.mp hi).2 (mem_filter.mp hj).2
    _ = 2 := by simp [Label]

theorem boundary_mem (s : B.Single a x)
    (m : B.Multi (turn x j)) : j ∈ B.boundary a x := by
  obtain ⟨b,ne,mb⟩ : ∃ b, b≠a ∧ B.mark b (turn x j) := by
    obtain ⟨u,v,n,hu,hv⟩ := m
    by_cases h : u=a
    · exact ⟨v,h ▸ n.symm,hv⟩
    · exact ⟨u,h,hu⟩
  have inb : j ∈ B.block b := by
    by_contra ext
    exact ne (s.2 b ((B.stable ext x).mp mb))
  exact mem_biUnion.mpr ⟨b,mem_erase.mpr ⟨ne,mem_univ _⟩,mem_filter.mpr ⟨inb,mb⟩⟩

namespace Painting
variable (T : B.Painting) (F : SimpleGraph (Vertex d))

def Extra (a : Label) (x : Vertex d) (j : Fin d) : Prop :=
  Uses F x j ∧ j ∉ B.block a ∧ B.Single a x ∧ B.Single a (turn x j) ∧ phase x j ≠ T.tune j a

variable {F}
theorem corner_multi (ext : T.seed ≤ F) (sat : Saturated F) (ne : i ≠ j)
    (e : T.Extra F a x i) (g : T.Extra F a x j) : B.Multi (turn (turn x i) j) := by
  by_contra clean
  have s := B.single_of ((B.stable g.2.1 (turn x i)).mpr e.2.2.2.1.1) clean
  have u : T.Row (turn x i) j := ⟨a,e.2.2.2.1,s,phase_swap ne g.2.2.2.2⟩
  have v : T.Row (turn x j) i :=
    ⟨a,g.2.2.2.1,by rw [turn_comm]; exact s,phase_swap ne.symm e.2.2.2.2⟩
  exact (free_iff sat.1).mp sat.2.1 x i j ne e.1 g.1
    (ext (T.use_seed.mpr (.inr (.inr u)))) (ext (T.use_seed.mpr (.inr (.inr v))))

theorem extras_at (perf : B.Perfect) (ext : T.seed ≤ F) (sat : Saturated F) (a : Label) (x : Vertex d) :
    ∑ j, hit (T.Extra F a x j) ≤ 3 * hit (B.mark a x) := by
  rw [hit_eq_card]
  by_cases h : ∃ i, T.Extra F a x i
  · obtain ⟨i,e⟩ := h
    rw [hit_of e.2.2.1.1,mul_one]
    have sub : (univ.filter (T.Extra F a x)) ⊆ insert i (B.boundary a (turn x i)) := by
      intro j hj
      have g := (mem_filter.mp hj).2
      by_cases eq : i=j
      · exact mem_insert.mpr (.inl eq.symm)
      exact mem_insert.mpr (.inr (boundary_mem e.2.2.2.1 (T.corner_multi ext sat eq e g)))
    have sz := card_insert_le i (B.boundary a (turn x i))
    have bd := B.boundary_le perf a (turn x i)
    exact (card_le_card sub).trans (by omega)
  · rw [filter_eq_empty_iff.mpr (fun i _ e => h ⟨i,e⟩),card_empty]
    exact Nat.zero_le _

theorem extras_count (perf : B.Perfect) (ext : T.seed ≤ F) (sat : Saturated F) (a : Label) :
    ∑ x, ∑ j, hit (T.Extra F a x j) ≤ 3 * B.centers a := by
  rw [centers,mul_sum]
  exact sum_le_sum fun x _ => T.extras_at perf ext sat a x

#print axioms CubeSquare.Frame.Painting.corner_multi
#print axioms CubeSquare.Frame.Painting.extras_count

end Painting
end
end CubeSquare.Frame
