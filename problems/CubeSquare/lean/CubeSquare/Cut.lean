import CubeSquare.Frame

/-! High and low vertices, oriented incidences, and the handshake budget. -/
namespace CubeSquare.Flow
open SimpleGraph Finset
open scoped Classical
noncomputable section
variable {d : ℕ}

theorem flip_sum {M : Type} [AddCommMonoid M] (f : Vertex d → Fin d → M) :
    ∑ x, ∑ j, f (turn x j) j = ∑ x, ∑ j, f x j := by
  rw [sum_comm,sum_comm (f:=f)]
  exact sum_congr rfl fun j _ => sum_turn j (fun x => f x j)

variable (G : SimpleGraph (Vertex d)) (b : ℕ)

def High (x : Vertex d) : Prop := b < (axes G x).card
def Side (x : Vertex d) (i : Fin d) : Prop :=
  Uses G x i ∧ ¬High G b x ∧ High G b (turn x i)
def Inward (h : Vertex d) (i : Fin d) : Prop :=
  Uses G h i ∧ High G b h ∧ ¬High G b (turn h i)
def Core (h : Vertex d) (i : Fin d) : Prop :=
  Uses G h i ∧ High G b h ∧ High G b (turn h i)

def k (x : Vertex d) := ∑ i, hit (Side G b x i)
def p (h : Vertex d) := ∑ i, hit (Inward G b h i)
def q (h : Vertex d) := ∑ i, hit (Core G b h i)
def r (h : Vertex d) := ∑ i, hit (¬Uses G h i)
def P := ∑ h, p G b h
def Q := ∑ h, q G b h
def bigCount := ∑ x, hit (High G b x)

theorem inward_back (x : Vertex d) (i : Fin d) :
    Inward G b (turn x i) i ↔ Side G b x i := by
  simp only [Inward,Side,Uses,turn_twice]
  exact ⟨fun h => ⟨h.1.symm,h.2.2,h.2.1⟩,fun h => ⟨h.1.symm,h.2.2,h.2.1⟩⟩

theorem sum_k : ∑ x, k G b x = P G b := by
  unfold P p k
  rw [←flip_sum (fun h i => hit (Inward G b h i))]
  simp_rw [inward_back]

theorem incidence (h : Vertex d) : p G b h + q G b h + r G h ≤ d := by
  unfold p q r
  rw [←sum_add_distrib,←sum_add_distrib]
  calc
    _ ≤ ∑ _i : Fin d, 1 := by
      refine sum_le_sum fun i _ => ?_
      by_cases use : Uses G h i
      · by_cases way : High G b (turn h i) <;> by_cases hi : High G b h <;>
          simp [Core,Inward,use,hi,way,hit]
      · simp [Core,Inward,use,hit]
    _ = d := by simp

theorem high_small (sub : G ≤ host d) :
    b*bigCount G b ≤ 2 * Nat.card G.edgeSet := by
  rw [bigCount,mul_sum,←sum_axes sub]
  refine sum_le_sum fun x _ => ?_
  by_cases hx : High G b x
  · rw [hit_of hx,mul_one]
    exact Nat.le_of_lt hx
  · rw [miss_of hx,mul_zero]
    exact Nat.zero_le _

theorem cut_budget (sub : G ≤ host d) :
    2*P G b + Q G b ≤ 2 * Nat.card G.edgeSet := by
  have step (x : Vertex d) : k G b x + p G b x + q G b x ≤ (axes G x).card := by
    unfold k p q
    rw [←sum_add_distrib,←sum_add_distrib]
    change _ ≤ (univ.filter (Uses G x)).card
    rw [←hit_eq_card]
    refine sum_le_sum fun i _ => ?_
    by_cases use : Uses G x i
    · by_cases hi : High G b x <;> by_cases way : High G b (turn x i) <;>
        simp [Side,Inward,Core,use,hi,way,hit]
    · simp [Side,Inward,Core,use,hit]
  have all := sum_le_sum (s:=univ) fun x _ => step x
  rw [sum_add_distrib,sum_add_distrib,sum_axes sub,sum_k] at all
  rw [two_mul]
  exact all

#print axioms CubeSquare.Flow.sum_k
#print axioms CubeSquare.Flow.high_small
#print axioms CubeSquare.Flow.cut_budget

end
end CubeSquare.Flow
