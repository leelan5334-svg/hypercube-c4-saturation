import CubeSquare.Choice

/-! Two assigned paths with the same first edge force at least one absent edge.
The double sum accounts for both orientations of a pair explicitly. -/
namespace CubeSquare.Flow
open SimpleGraph Finset
open scoped Classical
noncomputable section
variable {d : ℕ} {G : SimpleGraph (Vertex d)}

theorem wedge (sat : Saturated G) (h : Vertex d) (D : Finset (Fin d))
    (sub : ∀ i ∈ D, Uses G h i) :
    D.card^2 ≤ D.card + 2 * ∑ i ∈ D, r G (turn h i) := by
  let absent (i j : Fin d) := hit (¬Uses G (turn h i) j)
  have pair (i : Fin d) (hi : i ∈ D) (j : Fin d) (hj : j ∈ D) :
      1 ≤ (if i=j then 1 else 0) + absent i j + absent j i := by
    by_cases e : i=j
    · rw [ite_eq_left e]
      omega
    by_cases f : Uses G (turn h i) j
    · have g : ¬Uses G (turn h j) i :=
        (free_iff sat.1).mp sat.2.1 h i j e (sub i hi) (sub j hj) f
      unfold absent
      rw [hit_of g]
      omega
    unfold absent
    rw [hit_of f]
    omega
  have all := sum_le_sum fun i hi => sum_le_sum fun j hj => pair i hi j hj
  simp_rw [sum_add_distrib] at all
  have diag : ∑ i ∈ D, ∑ j ∈ D, (if i=j then 1 else 0 : ℕ) = D.card := by
    calc
      _ = ∑ _i ∈ D, 1 := sum_congr rfl fun i hi => by simp [hi]
      _ = _ := by simp
  have rev : ∑ i ∈ D, ∑ j ∈ D, absent j i = ∑ i ∈ D, ∑ j ∈ D, absent i j := sum_comm
  have left : (∑ _i ∈ D, ∑ _j ∈ D, 1 : ℕ) = D.card^2 := by simp [pow_two]
  have bound : ∑ i ∈ D, ∑ j ∈ D, absent i j ≤ ∑ i ∈ D, r G (turn h i) := by
    exact sum_le_sum fun i _ => sum_le_sum_of_subset (subset_univ D)
  rw [diag,rev,left] at all
  omega

variable (G) (b : ℕ)

theorem rev_choice (x : Vertex d) (j i : Fin d) :
    Chosen G b (turn x j) j i ↔ Chosen G b x j i :=
  ⟨fun h => by simpa using h.back,fun h => h.back⟩

theorem reverse_weight (i : Fin d) (f : Vertex d → ℕ) :
    ∑ x, ∑ j, hit (Chosen G b x j i) * f (turn x j) =
      ∑ x, t G b x i * f x := by
  rw [←flip_sum (fun x j => hit (Chosen G b x j i) * f (turn x j))]
  simp_rw [turn_twice,rev_choice,t,sum_mul]

theorem wedge_local (sat : Saturated G) (x : Vertex d) (i : Fin d) :
    (t G b x i)^2 ≤ t G b x i +
      2 * ∑ j, hit (Chosen G b x j i) * r G (turn (turn x j) i) := by
  let D := univ.filter fun j => Chosen G b x j i
  have sub (j : Fin d) (hj : j ∈ D) : Uses G (turn x i) j :=
    (mem_filter.mp hj).2.1.path.middle
  have step := wedge sat (turn x i) D sub
  have eq : t G b x i = D.card := hit_eq_card _ _
  have swap : ∑ j, hit (Chosen G b x j i) * r G (turn (turn x j) i) =
      ∑ j ∈ D, r G (turn (turn x i) j) := by
    unfold D
    rw [sum_filter]
    refine sum_congr rfl fun j _ => ?_
    rw [turn_comm x j i]
    by_cases h : Chosen G b x j i <;> simp [h,hit]
  rw [eq,swap]
  exact step

theorem weighted (f : Vertex d → ℕ) :
    ∑ x, ∑ i, ∑ j, hit (Chosen G b x j i) * f (turn (turn x j) i) =
      ∑ h, f h * W G b h := by
  have middle :
      ∑ x, ∑ i, ∑ j, hit (Chosen G b x j i) * f (turn (turn x j) i) =
      ∑ x, ∑ i, t G b x i * f (turn x i) := by
    rw [sum_comm,sum_comm (f:=fun x i => t G b x i * f (turn x i))]
    exact sum_congr rfl fun i _ => reverse_weight G b i (fun z => f (turn z i))
  rw [middle,←flip_sum (fun x i => t G b x i * f (turn x i))]
  simp_rw [turn_twice,←sum_mul]
  exact sum_congr rfl fun h _ => mul_comm _ _

theorem square_budget (sat : Saturated G) :
    A G b + 2*B G b + 2*C G b ≤ (2*d+1)*S G b := by
  have pairs := sum_le_sum (s:=univ) fun x _ => sum_le_sum (s:=univ) fun i _ =>
    wedge_local G b sat x i
  simp_rw [sum_add_distrib,←mul_sum] at pairs
  rw [weighted G b (r G)] at pairs
  change A G b ≤ S G b + 2 * ∑ h, r G h * W G b h at pairs
  have row (h : Vertex d) := Nat.mul_le_mul_right (W G b h) (incidence G b h)
  have acc := sum_le_sum (s:=univ) fun h _ => row h
  simp_rw [add_mul,sum_add_distrib] at acc
  rw [←mul_sum,weight_sum] at acc
  change B G b + C G b + ∑ h, r G h * W G b h ≤ d*S G b at acc
  nlinarith only [pairs,acc]

theorem charge_bound (sat : Saturated G) :
    3*A G b + 2*B G b ≤ (2*d+1)*S G b := by
  have step := square_budget G b sat
  have h := A_le_C G b
  omega

#print axioms CubeSquare.Flow.wedge
#print axioms CubeSquare.Flow.reverse_weight
#print axioms CubeSquare.Flow.square_budget
#print axioms CubeSquare.Flow.charge_bound
end
end CubeSquare.Flow
