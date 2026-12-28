import CubeSquare
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-! Hypercube coordinates, square faces and maximal completion. -/
namespace CubeSquare
open SimpleGraph Finset
open scoped Classical
noncomputable section
variable {d : ℕ} {x y z : Vertex d} {i j : Fin d}

def turn (x : Vertex d) (i : Fin d) : Vertex d :=
  fun k => if k = i then !(x k) else x k

@[simp] theorem turn_self (x : Vertex d) (i : Fin d) :
    turn x i i = !(x i) := by simp [turn]

theorem turn_other (x : Vertex d) (h : j ≠ i) : turn x i j = x j := by
  simp [turn,h]

@[simp] theorem turn_twice (x : Vertex d) (i : Fin d) :
    turn (turn x i) i = x := by
  ext k
  by_cases h : k=i <;> simp [turn,h]

theorem turn_comm (x : Vertex d) (i j : Fin d) :
    turn (turn x i) j = turn (turn x j) i := by
  ext k
  unfold turn
  split_ifs <;> rfl

@[simp] theorem turn_ne (x : Vertex d) (i : Fin d) : turn x i ≠ x := by
  intro e
  have := congrFun e i
  simp at this

theorem turn_inj (x : Vertex d) : Function.Injective (turn x) := by
  intro i j e
  by_contra ne
  have := congrFun e i
  rw [turn_self,turn_other x ne] at this
  simp at this

theorem turn_turn_ne (x : Vertex d) (h : i ≠ j) : turn (turn x i) j ≠ x := by
  intro e
  have := congrFun e i
  rw [turn_other _ h,turn_self] at this
  simp at this

theorem host_iff : (host d).Adj x y ↔ ∃ i, y = turn x i := by
  change hammingDist x y = 1 ↔ _
  rw [hammingDist, card_eq_one]
  constructor
  · rintro ⟨i,hi⟩
    refine ⟨i,?_⟩
    ext k
    have h : x k ≠ y k ↔ k=i := by
      simpa using show k ∈ (univ.filter fun l => x l ≠ y l) ↔ k ∈ ({i} : Finset (Fin d)) by rw [hi]
    by_cases kh : k=i
    · subst k
      have v := h.mpr rfl
      rw [turn_self]
      cases a : x i <;> cases b : y i <;> simp_all
    · exact (not_not.mp (mt h.mp kh)).symm.trans (turn_other x kh).symm
  · rintro ⟨i,rfl⟩
    refine ⟨i,?_⟩
    ext k
    by_cases h : k=i <;> simp [turn,h]

theorem host_turn (x : Vertex d) (i : Fin d) : (host d).Adj x (turn x i) :=
  host_iff.mpr ⟨i,rfl⟩

theorem fourth (h : i ≠ j) (e : z ≠ x) (hi : (host d).Adj (turn x i) z)
    (hj : (host d).Adj (turn x j) z) : z = turn (turn x i) j := by
  obtain ⟨k,rfl⟩ := host_iff.mp hi
  obtain ⟨l,eq⟩ := host_iff.mp hj
  by_cases a : k=j
  · rw [a]
  by_cases b : l=j
  · subst l
    exact (e (eq.trans (turn_twice x j))).elim
  have := congrFun eq j
  rw [turn_other _ (Ne.symm a),turn_other _ h.symm,turn_other _ (Ne.symm b),turn_self] at this
  simp at this

abbrev Uses (G : SimpleGraph (Vertex d)) (x : Vertex d) (i : Fin d) := G.Adj x (turn x i)

theorem uses_back {G : SimpleGraph (Vertex d)} (h : Uses G x i) : Uses G (turn x i) i := by
  simpa [Uses] using h.symm

theorem free_iff {G : SimpleGraph (Vertex d)} (sub : G ≤ host d) :
    Free G ↔ ∀ (x : Vertex d) (i j : Fin d), i ≠ j → Uses G x i → Uses G x j →
      Uses G (turn x i) j → Uses G (turn x j) i → False := by
  constructor
  · intro f x i j ne a b c g
    unfold Uses at g
    rw [turn_comm x j i] at g
    exact f (turn_turn_ne x ne).symm ((turn_inj x).ne ne) a c g.symm b.symm
  · intro f x a b y xb ay xa ab by' yx
    obtain ⟨i,rfl⟩ := host_iff.mp (sub xa)
    obtain ⟨j,rfl⟩ := host_iff.mp (sub yx.symm)
    have ne : i ≠ j := fun eq => ay (eq ▸ rfl)
    have eq := fourth ne xb.symm (sub ab) (sub by'.symm)
    subst b
    apply f x i j ne xa yx.symm ab
    unfold Uses
    rw [turn_comm x j i]
    exact by'.symm

theorem complete_free {G : SimpleGraph (Vertex d)} (sub : G ≤ host d) (f : Free G) :
    ∃ F, G ≤ F ∧ Saturated F := by
  obtain ⟨F,gF,⟨⟨s,h⟩,m⟩⟩ := Finite.exists_le_maximal
    (p:=fun K : SimpleGraph (Vertex d) => K ≤ host d ∧ Free K) (a:=G) ⟨sub,f⟩
  exact ⟨F,gF,s,h,fun K ltK sk fk => ltK.not_ge (m ⟨sk,fk⟩ ltK.le)⟩

def axes (G : SimpleGraph (Vertex d)) (x : Vertex d) : Finset (Fin d) :=
  univ.filter (Uses G x)

@[simp] theorem mem_axes {G : SimpleGraph (Vertex d)} : i ∈ axes G x ↔ Uses G x i := by
  simp [axes]

theorem sum_axes {G : SimpleGraph (Vertex d)} (sub : G ≤ host d) :
    ∑ x, (axes G x).card = 2 * Nat.card G.edgeSet := by
  classical
  have eq (x : Vertex d) : (axes G x).image (turn x) = G.neighborFinset x := by
    ext y
    rw [mem_image,mem_neighborFinset]
    constructor
    · rintro ⟨i,hi,rfl⟩
      exact mem_axes.mp hi
    · intro hy
      obtain ⟨i,rfl⟩ := host_iff.mp (sub hy)
      exact ⟨i,mem_axes.mpr hy,rfl⟩
  have count (x : Vertex d) : (axes G x).card = G.degree x := by
    rw [← card_image_of_injective _ (turn_inj x), eq, card_neighborFinset_eq_degree]
  simp_rw [count]
  rw [sum_degrees_eq_twice_card_edges,edgeFinset_card,Nat.card_eq_fintype_card]

@[simp] theorem card_vertices (d : ℕ) : Fintype.card (Vertex d) = 2^d := by
  simp [Vertex]

#print axioms CubeSquare.host_iff
#print axioms CubeSquare.free_iff
#print axioms CubeSquare.complete_free
#print axioms CubeSquare.sum_axes

end
end CubeSquare
