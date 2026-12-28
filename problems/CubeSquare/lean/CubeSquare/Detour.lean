import CubeSquare.Frame

/-! A missing edge of a maximal square-free graph has a three-step detour.
The two side edges use a single coordinate, in either traversal order. -/
namespace CubeSquare
open SimpleGraph Finset
open scoped Classical
noncomputable section
variable {d : ℕ} {G : SimpleGraph (Vertex d)} {x y : Vertex d} {i j : Fin d}

def addOne (G : SimpleGraph (Vertex d)) (x y : Vertex d) (ne : x ≠ y) :
    SimpleGraph (Vertex d) where
  Adj a b := G.Adj a b ∨ (a=x ∧ b=y) ∨ (a=y ∧ b=x)
  symm := by
    constructor
    rintro a b (h|⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · exact .inl h.symm
    · exact .inr (.inr ⟨rfl,rfl⟩)
    · exact .inr (.inl ⟨rfl,rfl⟩)
  loopless := by
    constructor
    rintro a (h|⟨h,g⟩|⟨h,g⟩)
    · exact h.ne rfl
    · exact ne (h.symm.trans g)
    · exact ne (g.symm.trans h)

private theorem use_new_edge {a b c f : Vertex d} {ne : x ≠ y}
    (ac : a ≠ c) (bf : b ≠ f) (ab : (addOne G x y ne).Adj a b)
    (bc : (addOne G x y ne).Adj b c) (cf : (addOne G x y ne).Adj c f)
    (fa : (addOne G x y ne).Adj f a) (new : ¬ G.Adj a b) :
    ∃ u v, G.Adj x u ∧ G.Adj u v ∧ G.Adj v y := by
  have bn := bc.ne
  have fn := fa.ne
  have z : (a=x ∧ b=y) ∨ (a=y ∧ b=x) := Or.resolve_left ab new
  have p : G.Adj b c := by
    rcases bc with h|h|h
    · exact h
    all_goals grind
  have q : G.Adj c f := by
    rcases cf with h|h|h
    · exact h
    all_goals grind
  have r : G.Adj f a := by
    rcases fa with h|h|h
    · exact h
    all_goals grind
  rcases z with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨_,_,r.symm,q.symm,p.symm⟩
  · exact ⟨_,_,p,q,r⟩

theorem paths_of_saturated (sat : Saturated G) (xy : (host d).Adj x y)
    (miss : ¬ G.Adj x y) : ∃ u v, G.Adj x u ∧ G.Adj u v ∧ G.Adj v y := by
  let F := addOne G x y xy.ne
  have ext : G < F := by
    refine lt_of_le_not_ge ?_ ?_
    · rw [le_iff_adj]
      exact fun _ _ h => .inl h
    · intro le
      exact miss (le (show F.Adj x y from .inr (.inl ⟨rfl,rfl⟩)))
  have sub : F ≤ host d := by
    rw [le_iff_adj]
    rintro a b (h|⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · exact sat.1 h
    · exact xy
    · exact xy.symm
  have notFree := sat.2.2 F ext sub
  unfold Free at notFree
  push Not at notFree
  obtain ⟨a,b,c,f,ac,bf,ab,bc,cf,fa,_⟩ := notFree
  by_cases h : G.Adj a b
  case neg => exact use_new_edge ac bf ab bc cf fa h
  by_cases k : G.Adj b c
  case neg => exact use_new_edge bf ac.symm bc cf fa ab k
  by_cases l : G.Adj c f
  case neg => exact use_new_edge ac.symm bf.symm cf fa ab bc l
  exact use_new_edge bf.symm ac fa ab bc cf (fun m => sat.2.1 ac bf h k l m)

structure Detour (G : SimpleGraph (Vertex d)) (x : Vertex d) (j i : Fin d) : Prop where
  distinct : i ≠ j
  first : Uses G x i
  last : Uses G (turn x j) i
  middle : Uses G (turn x i) j

theorem Detour.back (e : Detour G x j i) : Detour G (turn x j) j i := by
  refine ⟨e.distinct,e.last,by simpa using e.first,?_⟩
  rw [turn_comm x j i]
  exact uses_back e.middle

theorem missing_detour (sat : Saturated G) (miss : ¬Uses G x j) : ∃ i, Detour G x j i := by
  obtain ⟨a,b,ha,hab,hb⟩ := paths_of_saturated sat (host_turn x j) miss
  obtain ⟨i,rfl⟩ := host_iff.mp (sat.1 ha)
  have ne : i ≠ j := by rintro rfl; exact miss ha
  have bx : b ≠ x := by rintro rfl; exact miss hb
  have eq := fourth ne bx (sat.1 hab) (sat.1 hb.symm)
  subst b
  refine ⟨i,ne,ha,?_,hab⟩
  unfold Uses
  rw [turn_comm x j i]
  exact hb.symm

theorem saturated_iff_detours :
    Saturated G ↔ G ≤ host d ∧ Free G ∧ ∀ x j, ¬Uses G x j → ∃ i, Detour G x j i := by
  constructor
  · exact fun h => ⟨h.1,h.2.1,fun _ _ => missing_detour h⟩
  · rintro ⟨g,f,p⟩
    apply saturated_of_paths G g f
    intro a b e m
    obtain ⟨j,rfl⟩ := host_iff.mp e
    obtain ⟨i,h⟩ := p a j m
    refine ⟨_,_,h.first,h.middle,?_⟩
    rw [turn_comm a i j]
    exact h.last.symm

#print axioms CubeSquare.paths_of_saturated
#print axioms CubeSquare.missing_detour
#print axioms CubeSquare.saturated_iff_detours

end
end CubeSquare
