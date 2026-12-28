import CubeFlags.Global

/-! The full quadratic sums also contain coincident coordinate indices.
Their total correction is linear in the number of selected arcs times d. -/
namespace CubeSquare.Flags
open Finset
open scoped Classical
noncomputable section
variable {d : ℕ}

def ind (b : Bool) : ℤ := if b then 1 else 0
theorem ind_nonneg (b : Bool) : 0 ≤ ind b := by cases b <;> decide

def diag (j k : Fin d) : ℤ := if j=k then 1 else 0
theorem diag_nonneg (i j : Fin d) : 0 ≤ diag i j := by unfold diag; split <;> decide

theorem repetitions (i : Fin d) :
    (∑ j, ∑ k, (diag i j + diag j k + diag k i)) = 3*(d:ℤ) := by
  have r (j : Fin d) : ∑ k, diag j k = 1 := by simp [diag]
  have l (j : Fin d) : ∑ k, diag k j = 1 := by simp [diag]
  simp_rw [sum_add_distrib,r,l]
  simp [← mul_sum,r]
  ring

namespace Layer
variable (L : Layer d) (x : Vertex d) (i j k : Fin d)

def fee (x : Vertex d) (i j k : Fin d) : ℤ :=
  60000*ind (L.on x i)*(diag i j+diag j k+diag k i) +
    23040*(if j=k then ind (L.on (turn x j) i) else 0)

theorem fee_nonneg : 0 ≤ L.fee x i j k := by
  unfold fee
  apply add_nonneg
  · exact mul_nonneg (mul_nonneg (by decide) (ind_nonneg _))
      (add_nonneg (add_nonneg (diag_nonneg _ _) (diag_nonneg _ _)) (diag_nonneg _ _))
  exact mul_nonneg (by decide) (by split; exact ind_nonneg _; exact le_rfl)

theorem add_diagonals : L.part x i j k ≤ L.score x i j k + L.fee x i j k := by
  by_cases good : Good i j k
  · rw [part,ite_eq_left good]
    exact le_add_of_nonneg_right (L.fee_nonneg x i j k)
  rw [part,ite_eq_right good]
  by_cases e : L.on x i=true
  · rw [score,ite_eq_left e]
    have h := H_min (L.tag x i j) (L.tag x i k)
    have reps : (1:ℤ) ≤ diag i j+diag j k+diag k i := by
      unfold Good at good
      unfold diag
      split_ifs <;> first | decide | tauto
    have extra : 0 ≤ (if j=k then ind (L.on (turn x j) i) else 0) := by
      split; exact ind_nonneg _; exact le_rfl
    rw [fee,ind,ite_eq_left e]
    linarith only [h,reps,extra]
  have n : L.on x i=false := by simpa using e
  by_cases eq : j=k
  · subst k
    have h := absent_lower (L.on x j) (L.on (turn x i) j) (L.on (turn x j) i)
    rw [score,ite_eq_right e,fee,ind,ite_eq_right e,ite_eq_left rfl,ind]
    linarith only [h]
  have zero : L.score x i j k=0 := by
    have choices : i=j ∨ k=i := by unfold Good at good; tauto
    rcases choices with rfl|rfl <;> simp [score,n,absent,L.flip,z]
  rw [zero,zero_add]
  exact L.fee_nonneg x i j k

theorem fee_row : ∑ j, ∑ k, L.fee x i j k =
    180000*d*ind (L.on x i) + 23040 * ∑ j, ind (L.on (turn x j) i) := by
  unfold fee
  simp_rw [sum_add_distrib,←mul_sum]
  rw [repetitions]
  simp only [sum_ite_eq,mem_univ,ite_true]
  ring

def total := ∑ x, ∑ i, ind (L.on x i)
def scoreRow (x : Vertex d) (i : Fin d) := ∑ j, ∑ k, L.score x i j k

theorem fee_total : ∑ x, ∑ i, ∑ j, ∑ k, L.fee x i j k = 203040*d*L.total := by
  have swap : ∑ x, ∑ i, ∑ j, ind (L.on (turn x j) i) = d*L.total := by
    rw [sum_comm]
    have block (i : Fin d) :
        ∑ x, ∑ j, ind (L.on (turn x j) i) = d*∑ x, ind (L.on x i) := by
      rw [sum_comm]
      have eq (j : Fin d) := sum_turn j (fun x => ind (L.on x i))
      simp_rw [eq]
      simp
    simp_rw [block]
    rw [←mul_sum,sum_comm]
    rfl
  simp_rw [L.fee_row,sum_add_distrib,←mul_sum]
  rw [swap]
  unfold total
  ring

theorem score_bound :
    0 ≤ (∑ x, ∑ i, L.scoreRow x i) + 203040*d*L.total := by
  have all := sum_le_sum (s:=univ) fun x _ => sum_le_sum (s:=univ) fun i _ =>
    sum_le_sum (s:=univ) fun j _ => sum_le_sum (s:=univ) fun k _ => L.add_diagonals x i j k
  simp_rw [sum_add_distrib] at all
  rw [L.fee_total] at all
  exact L.global_nonnegative.trans all

#print axioms CubeSquare.Flags.Layer.fee_total
#print axioms CubeSquare.Flags.Layer.score_bound
end Layer
end
end CubeSquare.Flags
