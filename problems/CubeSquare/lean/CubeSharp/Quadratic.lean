import CubeSharp.Trace

/-! Retain the part of the final square that becomes essential for large width. -/
namespace CubeSquare.Sharp
open Finset
open CubeSquare.Flags (Layer Tag left right used ind sum_pair)
open scoped Classical
noncomputable section
variable {d : ℕ}

def correction (d w : ℤ) := (max (4590*w-2040*d) 0)^2
def widthTerm (d w : ℤ) := -22195200*d*w + 18496000*w^2 - correction d w
def edgePoly (d u v w : ℤ) :=
  10357182*d^2 - 5071950*d*(u+v) - 2340900*(u^2+v^2) + widthTerm d w

theorem keep_square (f : Fin d → Tag) :
    correction d (∑ j, used (f j)) ≤ (∑ j, v3 (f j))^2 := by
  have h := sum_le_sum (s:=univ) fun j _ => tail_component (f j)
  rw [sum_sub_distrib,←mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_comm _ 2040] at h
  unfold correction
  by_cases k : 0 ≤ 4590*(∑ j, used (f j))-2040*d
  · rw [max_eq_left k]
    exact pow_le_pow_left₀ k h 2
  · rw [max_eq_right (le_of_not_ge k)]
    simpa using sq_nonneg (∑ j, v3 (f j))

theorem sum_base (f : Fin d → Tag) :
    ∑ j, ∑ k, base (f j) (f k) =
      edgePoly d (∑ j, left (f j)) (∑ j, right (f j)) (∑ j, used (f j)) +
        correction d (∑ j, used (f j)) := by
  unfold base
  simp only [sum_sub_distrib,sum_add_distrib,←mul_sum,←sum_mul]
  simp [edgePoly,widthTerm,←mul_sum]
  ring

theorem quadratic (f : Fin d → Tag) :
    ∑ j, ∑ k, H (f j) (f k) ≤
      edgePoly d (∑ j, left (f j)) (∑ j, right (f j)) (∑ j, used (f j)) := by
  simp_rw [gram,sum_sub_distrib]
  rw [sum_base,sum_pair (fun j => v0 (f j)),sum_pair (fun j => v1 (f j)),
      sum_pair (fun j => v2 (f j)),sum_pair (fun j => v3 (f j))]
  linarith only [keep_square f,sq_nonneg (∑ j, v0 (f j)),sq_nonneg (∑ j, v1 (f j)),
    sq_nonneg (∑ j, v2 (f j))]

theorem missing_cost (a b c : Fin d → Bool) :
    ∑ j, ∑ k, absent (a j) (b j) (c j) (a k) (b k) (c k) ≤ 0 := by
  unfold absent
  simp_rw [←mul_sum,sum_add_distrib]
  rw [sum_pair (fun j => z (a j) (b j) (c j)),sum_pair (fun j => z (b j) (a j) (c j))]
  exact mul_nonpos_of_nonpos_of_nonneg (by decide) (add_nonneg (sq_nonneg _) (sq_nonneg _))

variable (L : Layer d) (x : Vertex d) (i : Fin d)

theorem edge_score :
    scoreRow L x i ≤ ind (L.on x i) * edgePoly d (L.deg x) (L.deg (turn x i)) (L.width x i) := by
  by_cases h : L.on x i = true
  · simp only [scoreRow,score,h,ite_true,ind,one_mul]
    have bound := quadratic (L.tag x i)
    simp_rw [fun j => (L.read_tag x i j).1,fun j => (L.read_tag x i j).2.1,
             fun j => (L.read_tag x i j).2.2] at bound
    exact bound
  · simp [scoreRow,score,h,ind]
    exact missing_cost (L.on x) (L.on (turn x i)) (fun j => L.on (turn x j) i)

#print axioms CubeSquare.Sharp.keep_square
#print axioms CubeSquare.Sharp.quadratic
#print axioms CubeSquare.Sharp.edge_score
end
end CubeSquare.Sharp
