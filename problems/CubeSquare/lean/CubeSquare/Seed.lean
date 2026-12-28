import CubeSquare.Parity

/-! An initial square-free graph. Its ordinary nonedges already close squares. -/
namespace CubeSquare.Frame
open SimpleGraph Finset
open scoped Classical
noncomputable section
variable {d : ℕ} {B : Frame d} {a b : Label} {i j : Fin d} {x y : Vertex d}

theorem Single.only (p : B.Single a x) (q : B.Single b x) : a=b := q.2 _ p.1

theorem Single.clean (s : B.Single a x) : ¬ B.Multi x := by
  rintro ⟨b,c,ne,h,k⟩
  exact ne ((s.2 _ h).trans (s.2 _ k).symm)

theorem Single.not_plain (s : B.Single a x) : ¬B.Plain x := fun p => p _ s.1

def Preferred (B : Frame d) (a : Label) (x : Vertex d) (i : Fin d) : Prop :=
  ∀ k ∈ B.block a, B.mark a (turn x k) → i ≤ k

theorem preferred_exists (h : ¬B.mark a x) :
    ∃ i ∈ B.block a, B.mark a (turn x i) ∧ B.Preferred a x i := by
  let S := (B.block a).filter fun j => B.mark a (turn x j)
  obtain ⟨k,hk,q⟩ := B.cover h
  have nz : S.Nonempty := ⟨k,mem_filter.mpr ⟨hk,q⟩⟩
  obtain ⟨m,n⟩ := mem_filter.mp (min'_mem S nz)
  exact ⟨_,m,n,fun j hj h' => min'_le S j (mem_filter.mpr ⟨hj,h'⟩)⟩

theorem Preferred.outside (h : B.Preferred a x i) (out : j ∉ B.block a) :
    B.Preferred a (turn x j) i := by
  intro k hk p
  rw [turn_comm x j k,B.stable out] at p
  exact h k hk p

def Spoke (B : Frame d) (x : Vertex d) (j : Fin d) : Prop :=
  B.Plain x ∧ ∃ a, j ∈ B.block a ∧ B.mark a (turn x j) ∧ B.Preferred a x j

namespace Painting
variable (T : B.Painting)

def Row (x : Vertex d) (j : Fin d) : Prop :=
  ∃ a, B.Single a x ∧ B.Single a (turn x j) ∧ phase x j = T.tune j a

def Keep (x : Vertex d) (j : Fin d) : Prop :=
  B.Spoke x j ∨ B.Spoke (turn x j) j ∨ T.Row x j

theorem back (e : T.Keep x j) : T.Keep (turn x j) j := by
  rw [Keep,turn_twice]
  rcases e with e|e|⟨a,h,g,p⟩
  · exact .inr (.inl e)
  · exact .inl e
  · exact .inr (.inr ⟨a,g,by simpa using h,by simpa using p⟩)

def seed : SimpleGraph (Vertex d) where
  Adj x y := ∃ j, y=turn x j ∧ T.Keep x j
  symm := by
    constructor
    rintro x y ⟨j,rfl,h⟩
    exact ⟨j,(turn_twice x j).symm,T.back h⟩
  loopless := by
    constructor
    rintro x ⟨j,e,_⟩
    exact turn_ne x j e.symm

theorem seed_le : T.seed ≤ host d := by
  rw [le_iff_adj]
  rintro x y ⟨j,rfl,_⟩
  exact host_turn x j

@[simp] theorem use_seed : Uses T.seed x j ↔ T.Keep x j := by
  constructor
  · rintro ⟨k,e,h⟩
    exact (turn_inj x e).symm ▸ h
  · exact fun h => ⟨j,rfl,h⟩

theorem clean (e : T.Keep x j) : ¬B.Multi x := by
  rcases e with e|e|⟨a,h,_⟩
  · rintro ⟨a,_,_,p,_⟩
    exact e.1 a p
  · obtain ⟨p,a,m,h,_⟩ := e
    have s := B.single_turn p m h
    rw [turn_twice] at s
    exact s.clean
  · exact h.clean

theorem from_plain (p : B.Plain x) (e : T.Keep x j) : B.Spoke x j := by
  rcases e with e|⟨_,a,_,h,_⟩|⟨a,h,_⟩
  · exact e
  · rw [turn_twice] at h
    exact (p a h).elim
  · exact (h.not_plain p).elim

theorem no_corner (ne : i ≠ j) (p : B.Plain x)
    (e : T.Keep x i) (f : T.Keep x j) (g : T.Keep (turn x i) j) : False := by
  obtain ⟨_,a,hi,ha,ai⟩ := T.from_plain p e
  obtain ⟨_,b,hj,hb,bj⟩ := T.from_plain p f
  have diff : a ≠ b := by
    rintro rfl
    exact ne (le_antisymm (ai _ hj hb) (bj _ hi ha))
  have ma := (B.stable (B.apart hj diff) (turn x i)).mpr ha
  have mb := (B.stable (B.apart hi diff.symm) (turn x j)).mpr hb
  rw [turn_comm x j i] at mb
  exact T.clean (T.back g) ⟨a,b,diff,ma,mb⟩

theorem must_row (ne : i ≠ j) (e : T.Keep x i) (f : T.Keep x j)
    (g : T.Keep (turn x i) j) : T.Row x i := by
  rcases e with e|e|e
  · exact (T.no_corner ne e.1 (.inl e) f g).elim
  · exact (T.no_corner ne e.1 (.inl e) g (by simpa using f)).elim
  · exact e

theorem seed_free : Free T.seed := by
  rw [free_iff T.seed_le]
  simp only [use_seed]
  intro x i j ne e f g k
  obtain ⟨a,s,_,p⟩ := T.must_row ne e f g
  obtain ⟨b,t,u,_⟩ := T.must_row ne.symm f e k
  obtain ⟨c,v,_,q⟩ := T.must_row ne k (T.back f) (by rw [turn_comm x j i]; exact T.back g)
  have ab := s.only t
  have bc := u.only v
  subst c
  subst b
  exact phase_ne x ne.symm (q.trans p.symm)

theorem covered (p : B.Plain x) (q : B.Plain (turn x j)) :
    ∃ i, i ≠ j ∧ T.Keep x i ∧ T.Keep (turn x j) i ∧ T.Keep (turn x i) j := by
  obtain ⟨a,out,h⟩ := T.both j (phase x j+1)
  obtain ⟨i,hi,ma,first⟩ := preferred_exists (p a)
  have ne : i ≠ j := by rintro rfl; contradiction
  have mb := (B.stable out (turn x i)).mpr ma
  rw [turn_comm x i j] at mb
  refine ⟨i,ne,.inl ⟨p,a,hi,ma,first⟩,.inl ⟨q,a,hi,mb,first.outside out⟩,.inr (.inr ?_)⟩
  exact ⟨a,B.single_turn p hi ma,by rw [turn_comm]; exact B.single_turn q hi mb,
    (phase_change x ne).trans h.symm⟩

theorem plain_missing {F : SimpleGraph (Vertex d)} (ext : T.seed ≤ F)
    (sat : Saturated F) (p : B.Plain x) (q : B.Plain (turn x j)) : ¬Uses F x j := by
  intro e
  obtain ⟨i,ne,h,k,g⟩ := T.covered p q
  exact (free_iff sat.1).mp sat.2.1 x i j ne (ext (T.use_seed.mpr h)) e
    (ext (T.use_seed.mpr g)) (ext (T.use_seed.mpr k))

#print axioms CubeSquare.Frame.Painting.seed_le
#print axioms CubeSquare.Frame.Painting.seed_free
#print axioms CubeSquare.Frame.Painting.covered
#print axioms CubeSquare.Frame.Painting.plain_missing
end Painting
end
end CubeSquare.Frame
