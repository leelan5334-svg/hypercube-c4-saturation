import CubeSquare.Detour
import CubeSquare.Cut

/-! Choose the least available side direction so that the two orientations
of each eligible missing edge use exactly the same path. -/
namespace CubeSquare.Flow
open SimpleGraph Finset
open scoped Classical
noncomputable section
variable {d : ℕ} {G : SimpleGraph (Vertex d)} {b : ℕ}
variable {x : Vertex d} {i j k' : Fin d}

structure Candidate (G : SimpleGraph (Vertex d)) (b : ℕ) (x : Vertex d) (j i : Fin d) : Prop where
  missing : ¬Uses G x j
  lowL : ¬High G b x
  lowR : ¬High G b (turn x j)
  path : Detour G x j i
  highL : High G b (turn x i)
  highR : High G b (turn (turn x j) i)

def Chosen (G : SimpleGraph (Vertex d)) (b : ℕ) (x : Vertex d) (j i : Fin d) : Prop :=
  Candidate G b x j i ∧ ∀ l, Candidate G b x j l → i ≤ l

theorem Candidate.back (h : Candidate G b x j i) : Candidate G b (turn x j) j i := by
  refine ⟨?_,h.lowR,by simpa using h.lowL,h.path.back,h.highR,by simpa using h.highL⟩
  intro e
  exact h.missing (by simpa using uses_back e)

theorem Chosen.back (h : Chosen G b x j i) : Chosen G b (turn x j) j i := by
  exact ⟨h.1.back,fun l c => h.2 l (by simpa using c.back)⟩

theorem Chosen.unique (h : Chosen G b x j i) (e : Chosen G b x j k') : i=k' :=
  le_antisymm (h.2 _ e.1) (e.2 _ h.1)

theorem choose_one (h : Candidate G b x j i) : ∃ l, Chosen G b x j l := by
  let s := univ.filter (Candidate G b x j)
  have nz : s.Nonempty := ⟨i,mem_filter.mpr ⟨mem_univ _,h⟩⟩
  exact ⟨s.min' nz,(mem_filter.mp (min'_mem s nz)).2,
    fun l e => min'_le s l (mem_filter.mpr ⟨mem_univ _,e⟩)⟩

variable (G b)

def countAt (x : Vertex d) (j : Fin d) := ∑ i, hit (Chosen G b x j i)
def t (x : Vertex d) (i : Fin d) := ∑ j, hit (Chosen G b x j i)
def s (x : Vertex d) := ∑ i, t G b x i
def S := ∑ x, s G b x
def W (h : Vertex d) := ∑ i, t G b (turn h i) i
def A := ∑ x, ∑ i, (t G b x i)^2
def B := ∑ h, p G b h * W G b h
def C := ∑ h, q G b h * W G b h

theorem one_at (x : Vertex d) (j : Fin d) : countAt G b x j ≤ 1 := by
  rw [countAt,hit_eq_card]
  exact card_le_one.mpr fun _ h _ e => (mem_filter.mp h).2.unique (mem_filter.mp e).2

theorem row_sum (x : Vertex d) : s G b x = ∑ j, countAt G b x j := by
  unfold s t countAt
  exact sum_comm

theorem row_le (x : Vertex d) : s G b x ≤ d := by
  rw [row_sum]
  exact (sum_le_sum (s:=univ) (fun j _ => one_at G b x j)).trans (by simp)

theorem total_le : S G b ≤ d*2^d := by
  have c := sum_le_sum (s:=univ) (fun x _ => row_le G b x)
  rw [sum_const,smul_eq_mul,card_univ,card_vertices,mul_comm] at c
  exact c

theorem weight_sum : ∑ h, W G b h = S G b := flip_sum (t G b)

theorem only_side (x : Vertex d) (i : Fin d) (off : ¬Side G b x i) : t G b x i = 0 := by
  refine sum_eq_zero fun j _ => miss_of fun c => ?_
  exact off ⟨c.1.path.first,c.1.lowL,c.1.highL⟩

theorem to_core (x : Vertex d) (i : Fin d) : t G b x i ≤ q G b (turn x i) := by
  apply sum_le_sum
  intro j _
  apply hit_le
  intro e
  exact ⟨e.1.path.middle,e.1.highL,by rw [turn_comm]; exact e.1.highR⟩

theorem W_le (h : Vertex d) : W G b h ≤ p G b h * q G b h := by
  rw [W,p,sum_mul]
  refine sum_le_sum fun i _ => ?_
  by_cases e : Inward G b h i
  · rw [hit_of e,one_mul]
    simpa using to_core G b (turn h i) i
  · have no : ¬Side G b (turn h i) i := by
      rw [←inward_back,turn_twice]
      exact e
    rw [only_side G b _ _ no]
    exact Nat.zero_le _

theorem A_le_C : A G b ≤ C G b := by
  unfold A C W
  rw [←flip_sum (fun x i => (t G b x i)^2)]
  refine sum_le_sum fun h _ => ?_
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [pow_two]
  have le : t G b (turn h i) i ≤ q G b h := by simpa using to_core G b (turn h i) i
  exact Nat.mul_le_mul_right _ le

#print axioms CubeSquare.Flow.Chosen.back
#print axioms CubeSquare.Flow.Chosen.unique
#print axioms CubeSquare.Flow.total_le
#print axioms CubeSquare.Flow.W_le
#print axioms CubeSquare.Flow.A_le_C
end
end CubeSquare.Flow
