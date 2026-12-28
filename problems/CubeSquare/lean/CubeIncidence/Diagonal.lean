import CubeIncidence.Trace

/-! The omitted diagonal pairs have total cost at most 60 times the
squared dimension per active vertex, in units of 30000². -/
namespace CubeSquare.Incidence
open Finset hiding diag
open CubeSquare.Flags (Good diag diag_nonneg repetitions)
open scoped Classical
noncomputable section
namespace Layer
variable {d : ℕ} (L : Layer d) (x : Vertex d) (i j k : Fin d)

def activeCount : ℤ := ∑ x, ((live (L.tone x)).toNat:ℤ)
def charge (x : Vertex d) (i j k : Fin d) : ℤ :=
  fee (L.tone x) (L.tone (turn x i))*(diag i j+diag j k+diag k i)

theorem add_diag :
    L.part x i j k ≤ L.score x i j k + L.charge x i j k := by
  have pos : 0 ≤ fee (L.tone x) (L.tone (turn x i)) := by unfold fee; positivity
  unfold charge
  by_cases g : Good i j k
  · rw [part,ite_eq_left g]
    exact le_add_of_nonneg_right (mul_nonneg pos
      (add_nonneg (add_nonneg (diag_nonneg _ _) (diag_nonneg _ _)) (diag_nonneg _ _)))
  rw [part,ite_eq_right g]
  have reps : (1:ℤ) ≤ diag i j+diag j k+diag k i := by
    unfold Good at g
    unfold diag
    split_ifs <;> first | decide | tauto
  have z := lower (L.tone x) (L.tone (turn x i)) _ (L.wing x i j) (L.wing x i k) (L.ends x i)
  unfold score
  linarith only [z,mul_le_mul_of_nonneg_left reps pos]

theorem sum_fee :
    ∑ x, ∑ i, fee (L.tone x) (L.tone (turn x i)) = 18000000000*d*L.activeCount := by
  have swap := Flow.flip_sum (fun x (_i : Fin d) => ((live (L.tone x)).toNat:ℤ))
  unfold fee
  simp_rw [←mul_sum,sum_add_distrib]
  rw [swap]
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,←mul_sum]
  unfold activeCount
  ring

theorem charge_sum : ∑ x, ∑ i, ∑ j, ∑ k, L.charge x i j k = 54000000000*(d:ℤ)^2*L.activeCount := by
  have row (y : Vertex d) (r : Fin d) :
      ∑ j, ∑ k, L.charge y r j k = fee (L.tone y) (L.tone (turn y r))*(3*d) := by
    unfold charge
    simp_rw [←mul_sum,repetitions]
  simp_rw [row,←sum_mul]
  rw [L.sum_fee]
  ring

theorem full (verified : LocalValid) :
    0 ≤ (∑ x, ∑ i, ∑ j, ∑ k, L.score x i j k) + 54000000000*(d:ℤ)^2*L.activeCount := by
  have h := sum_le_sum (s:=univ) fun x _ => sum_le_sum (s:=univ) fun i _ =>
    sum_le_sum (s:=univ) fun j _ => sum_le_sum (s:=univ) fun k _ => L.add_diag x i j k
  simp_rw [sum_add_distrib] at h
  rw [L.charge_sum] at h
  exact (L.global_nonnegative verified).trans h

#print axioms CubeSquare.Incidence.Layer.charge_sum
#print axioms CubeSquare.Incidence.Layer.full
end Layer
end
end CubeSquare.Incidence
