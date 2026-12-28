import CubeSquare.Ledger
import CubeSquare.Cap
import CubeSquare.Bound

/-! A square-saturation bound for arbitrary radius-one covers.
No independence or uniqueness of the centres is used. -/
namespace CubeSquare.Frame
open SimpleGraph Finset
open scoped Classical
noncomputable section
variable {d : ℕ} {B : Frame d} {a : Label} {x : Vertex d} {i j : Fin d}
variable {F : SimpleGraph (Vertex d)}

def nearby (B : Frame d) (x : Vertex d) := ∑ j, hit (B.Multi (turn x j))

theorem nearby_count (B : Frame d) : ∑ x, B.nearby x = d * B.overlaps := by
  unfold nearby
  rw [reverse_count (fun y _ => hit (B.Multi y))]
  simp [overlaps,←mul_sum]

namespace Painting
variable (T : B.Painting)

theorem extra_back (e : T.Extra F a x i) : T.Extra F a (turn x i) i :=
  ⟨uses_back e.1,e.2.1,e.2.2.2.1,by simpa using e.2.2.1,by simpa using e.2.2.2.2⟩

theorem across (ext : T.seed ≤ F) (sat : Saturated F) (e : T.Extra F a x i) :
    Caps.load (T.Extra F a) (turn x i) ≤ hit (B.mark a x) + B.nearby x := by
  rw [Caps.load,hit_eq_card,hit_of e.2.2.1.1,nearby,hit_eq_card]
  let D := univ.filter fun j => B.Multi (turn x j)
  have sub : (univ.filter (T.Extra F a (turn x i))) ⊆ insert i D := by
    intro j hj
    by_cases eq : i=j
    · exact mem_insert.mpr (.inl eq.symm)
    have corner := T.corner_multi ext sat eq (T.extra_back e) (mem_filter.mp hj).2
    rw [turn_twice] at corner
    exact mem_insert.mpr (.inr (mem_filter.mpr ⟨mem_univ _,corner⟩))
  exact (card_le_card sub).trans (by rw [add_comm]; exact card_insert_le _ _)

theorem repairs (ext : T.seed ≤ F) (sat : Saturated F) (a : Label) :
    ∑ x, ∑ j, hit (T.Extra F a x j) ≤ B.centers a + d * B.overlaps := by
  have h := Caps.sum_bound (T.Extra F a) (fun x => hit (B.mark a x)+B.nearby x)
    (fun _ _ => T.extra_back) (fun _ _ => T.across ext sat)
  rw [sum_add_distrib,nearby_count] at h
  exact h

end Painting

theorem cover_bound (B : Frame d) (large : ∀ a, 2 ≤ (B.extDirs a).card) :
    ∃ M, Realizes d M ∧ 4*M ≤ 10*d*B.overlaps +
      ∑ a, (3*(B.block a).card+d+2) * B.centers a := by
  obtain ⟨T⟩ := B.painting_exists
  obtain ⟨F,ext,sat⟩ := complete_free T.seed_le T.seed_free
  have h := T.raw_budget ext sat (T.repairs ext sat) large
  have eq (a : Label) :
      (4*(B.block a).card+(B.extDirs a).card)*B.centers a +
        2*(B.centers a+d*B.overlaps) =
      (3*(B.block a).card+d+2)*B.centers a + 2*d*B.overlaps := by
    nlinarith only [congrArg (fun z => z*B.centers a) (B.ext_card a)]
  simp_rw [eq] at h
  rw [sum_add_distrib,sum_const,smul_eq_mul,card_univ,show Fintype.card Label=3 by decide] at h
  exact ⟨_,⟨F,sat,rfl⟩,by nlinarith only [h]⟩

def weight (B : Frame d) : ℕ :=
  10*d*(B.pairs 0 1+B.pairs 0 2+B.pairs 1 2)+(2*d+2)*(B.centers 0+B.centers 1+B.centers 2)

theorem balanced_bound (B : Frame d) (hd : 3 ≤ d) (size : ∀ a, 3*(B.block a).card ≤ d) :
    ∃ M, Realizes d M ∧ 4*M ≤ B.weight := by
  have large (a : Label) : 2 ≤ (B.extDirs a).card := by
    have h := B.ext_card a
    have l := size a
    omega
  obtain ⟨M,m,h⟩ := B.cover_bound large
  refine ⟨M,m,h.trans ?_⟩
  unfold weight
  refine Nat.add_le_add (Nat.mul_le_mul_left _ B.overlap_bound) ?_
  rw [←three_sum B.centers,mul_sum]
  refine sum_le_sum fun a _ => Nat.mul_le_mul_right _ ?_
  have := size a
  omega

#print axioms CubeSquare.Frame.Painting.across
#print axioms CubeSquare.Frame.Painting.repairs
#print axioms CubeSquare.Frame.cover_bound
#print axioms CubeSquare.Frame.balanced_bound
end
end CubeSquare.Frame
