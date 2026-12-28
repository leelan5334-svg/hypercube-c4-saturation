import CubeSquare.Choice

/-! An explicit count of all directed host edges not assigned a high-high detour. -/
namespace CubeSquare.Flow
open SimpleGraph Finset
open scoped Classical
noncomputable section
variable {d : ℕ} (G : SimpleGraph (Vertex d)) (b : ℕ)

def lowStep (x : Vertex d) (j : Fin d) :=
  ∑ i, hit (Uses G x i ∧ ¬High G b (turn x i) ∧ Uses G (turn x i) j)

def loss := d*2^d - S G b

theorem partition : S G b + loss G b = d*2^d := Nat.add_sub_of_le (total_le G b)

theorem low_step_le (x : Vertex d) : ∑ j, lowStep G b x j ≤ b * (axes G x).card := by
  unfold lowStep
  rw [sum_comm]
  change _ ≤ b * (univ.filter (Uses G x)).card
  rw [←hit_eq_card,mul_sum]
  refine sum_le_sum fun i _ => ?_
  by_cases e : Uses G x i
  · by_cases h : High G b (turn x i)
    · simp [e,h,hit]
    simp only [e, h, not_false_eq_true, true_and,hit_eq_card,hit_of,mul_one]
    exact le_of_not_gt h
  · simp [e,hit]

theorem low_cost (sub : G ≤ host d) :
    ∑ x, ∑ j, lowStep G b x j ≤ b * (2 * Nat.card G.edgeSet) := by
  rw [←sum_axes sub,mul_sum]
  exact sum_le_sum fun x _ => low_step_le G b x

theorem edge_account (sat : Saturated G) (x : Vertex d) (j : Fin d) :
    1 ≤ countAt G b x j + hit (Uses G x j) + hit (High G b x) +
      hit (High G b (turn x j)) + lowStep G b x j + lowStep G b (turn x j) j := by
  by_cases e : Uses G x j
  · rw [hit_of e]; omega
  by_cases u : High G b x
  · rw [hit_of u]; omega
  by_cases v : High G b (turn x j)
  · rw [hit_of v]; omega
  obtain ⟨i,h⟩ := missing_detour sat e
  by_cases a : High G b (turn x i)
  · by_cases c : High G b (turn (turn x j) i)
    · obtain ⟨l,m⟩ := choose_one (show Candidate G b x j i from ⟨e,u,v,h,a,c⟩)
      have sub : hit (Chosen G b x j l) ≤ countAt G b x j :=
        single_le_sum (f:=fun t => hit (Chosen G b x j t)) (fun _ _ => Nat.zero_le _) (mem_univ l)
      rw [hit_of m] at sub
      omega
    have path := h.back
    let P := fun l => Uses G (turn x j) l ∧ ¬High G b (turn (turn x j) l) ∧ Uses G (turn (turn x j) l) j
    have good : P i := ⟨path.first,c,path.middle⟩
    have sub : hit (P i) ≤ lowStep G b (turn x j) j :=
      single_le_sum (f:=fun t => hit (P t)) (fun _ _ => Nat.zero_le _) (mem_univ i)
    rw [hit_of good] at sub
    omega
  let P := fun l => Uses G x l ∧ ¬High G b (turn x l) ∧ Uses G (turn x l) j
  have good : P i := ⟨h.first,a,h.middle⟩
  have sub : hit (P i) ≤ lowStep G b x j :=
    single_le_sum (f:=fun t => hit (P t)) (fun _ _ => Nat.zero_le _) (mem_univ i)
  rw [hit_of good] at sub
  omega

theorem loss_aux (sat : Saturated G) :
    loss G b ≤ 2*Nat.card G.edgeSet + 2*d*bigCount G b + 4*b*Nat.card G.edgeSet := by
  have all := sum_le_sum (s:=univ) fun x _ => sum_le_sum (s:=univ) fun j _ =>
    edge_account G b sat x j
  simp_rw [sum_add_distrib] at all
  rw [total_edges sat.1,flip_sum (lowStep G b),flip_sum (fun y _ => hit (High G b y))] at all
  have hS : ∑ x, ∑ j, countAt G b x j = S G b := by simp_rw [←row_sum]; rfl
  have hH : ∑ x, ∑ _j : Fin d, hit (High G b x) = d * bigCount G b := by
    simp [bigCount,sum_const,←mul_sum]
  rw [hS,hH] at all
  have n : (∑ _x : Vertex d, ∑ _j : Fin d, 1 : ℕ) = d * 2^d := by simp [mul_comm]
  rw [n] at all
  nlinarith only [all,partition G b,low_cost G b sat.1]

theorem loss_bound (sat : Saturated G) :
    b * loss G b ≤ (2*b + 4*b^2 + 4*d)*Nat.card G.edgeSet := by
  have e := Nat.mul_le_mul_left b (loss_aux G b sat)
  have h := Nat.mul_le_mul_left (2*d) (high_small G b sat.1)
  nlinarith only [e,h]

#print axioms CubeSquare.Flow.partition
#print axioms CubeSquare.Flow.edge_account
#print axioms CubeSquare.Flow.loss_bound

end
end CubeSquare.Flow
