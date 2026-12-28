import CubeFlags.Diagonal

/-! Summation of the two integer score tables, including the negative
square terms for absent root edges. -/
namespace CubeSquare.Flags
open Finset
open scoped Classical
noncomputable section
variable {d : ℕ}

def widthTerm (d w : ℤ) := -89600*d*w + 51200*w^2
def edgePoly (d u v w : ℤ) :=
  56976*d^2 - 36000*d*(u+v) - 8640*(u^2+v^2) + widthTerm d w

theorem sum_pair (f : Fin d → ℤ) :
    ∑ j, ∑ k, f j * f k = (∑ j, f j)^2 := by
  simp_rw [←mul_sum]
  rw [←sum_mul,sq]

theorem sum_base (f : Fin d → Tag) :
    ∑ j, ∑ k, base (f j) (f k) =
      edgePoly d (∑ j, left (f j)) (∑ j, right (f j)) (∑ j, used (f j)) := by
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
  exact sub_le_self _ (sq_nonneg _) |>.trans ((sub_le_self _ (sq_nonneg _)).trans
    ((sub_le_self _ (sq_nonneg _)).trans (sub_le_self _ (sq_nonneg _))))

theorem missing_cost (a b c : Fin d → Bool) :
    ∑ j, ∑ k, absent (a j) (b j) (c j) (a k) (b k) (c k) ≤ 0 := by
  unfold absent
  simp_rw [←mul_sum,sum_add_distrib]
  rw [sum_pair (fun j => z (a j) (b j) (c j)),sum_pair (fun j => z (b j) (a j) (c j))]
  exact mul_nonpos_of_nonpos_of_nonneg (by decide) (add_nonneg (sq_nonneg _) (sq_nonneg _))

theorem tell (a b c w : Bool) (quiet : w → a=false ∧ b=false) :
    left (flag a b c w)=ind a ∧ right (flag a b c w)=ind b ∧ used (flag a b c w)=ind w := by
  cases w
  · cases a <;> cases b <;> cases c <;> decide
  · obtain ⟨rfl,rfl⟩ := quiet rfl
    cases c <;> decide

namespace Layer
variable (L : Layer d) (x : Vertex d) (i j : Fin d)
def deg (x : Vertex d) : ℤ := ∑ i, ind (L.on x i)
def width (x : Vertex d) (i : Fin d) : ℤ := ∑ j, ind (L.reserve x i j)

theorem read_tag :
    left (L.tag x i j) = ind (L.on x j) ∧ right (L.tag x i j) = ind (L.on (turn x i) j) ∧
    used (L.tag x i j) = ind (L.reserve x i j) := by
  refine tell _ _ _ _ fun h => ?_
  simpa only [L.flip] using L.quiet x i j h j

theorem edge_score :
    L.scoreRow x i ≤ ind (L.on x i) * edgePoly d (L.deg x) (L.deg (turn x i)) (L.width x i) := by
  by_cases h : L.on x i = true
  · simp only [scoreRow,score,h,ite_true,ind,one_mul]
    have bound := quadratic (L.tag x i)
    simp_rw [fun j => (L.read_tag x i j).1,fun j => (L.read_tag x i j).2.1,
             fun j => (L.read_tag x i j).2.2] at bound
    exact bound
  · simp [scoreRow,score,h,ind]
    exact missing_cost (L.on x) (L.on (turn x i)) (fun j => L.on (turn x j) i)

#print axioms CubeSquare.Flags.quadratic
#print axioms CubeSquare.Flags.missing_cost
#print axioms CubeSquare.Flags.Layer.edge_score
end Layer
end
end CubeSquare.Flags
