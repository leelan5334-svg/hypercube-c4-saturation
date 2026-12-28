import CubeIncidence.Diagonal

/-! The matrices are sums of integer outer products. A polynomial
minorant bounds the cost of the middle edges after summation. -/
namespace CubeSquare.Incidence
open Finset
open CubeSquare.Flags (sum_pair)
open scoped Classical
noncomputable section
variable {d : ℕ}

def poly (d w : ℤ) : ℤ := 2850000000*d^2-5600000000*d*w+3200000000*w^2
def holes (f : Fin d → Wing) : ℤ := ∑ j, ((f j).hole.toNat:ℤ)

theorem sqsum (f : Fin d → Vec) : 0 ≤ ∑ j, ∑ k, dot (f j) (f k) := by
  simp only [dot,sum_add_distrib]
  rw [sum_pair (fun j => (f j).s0),
      sum_pair (fun j => (f j).s1),
      sum_pair (fun j => (f j).s2),
      sum_pair (fun j => (f j).s3),
      sum_pair (fun j => (f j).s4),
      sum_pair (fun j => (f j).s5),
      sum_pair (fun j => (f j).s6),
      sum_pair (fun j => (f j).s7),
      sum_pair (fun j => (f j).s8),
      sum_pair (fun j => (f j).s9),
      sum_pair (fun j => (f j).s10),
      sum_pair (fun j => (f j).s11),
      sum_pair (fun j => (f j).s12),
      sum_pair (fun j => (f j).s13)]
  positivity

theorem sum_raw (f : Fin d → Wing) :
    ∑ j, ∑ k, raw (f j).hole (f k).hole = poly d (holes f) := by
  unfold raw
  simp only [sum_add_distrib,sum_sub_distrib,←mul_sum,←sum_mul]
  simp [poly,holes,←mul_sum]
  ring

theorem sum_term (x y : Tone) (e : Bool) (f : Fin d → Wing) :
    ∑ j, ∑ k, term x y e (f j) (f k) ≤
      (d:ℤ)^2 * weight x e + if e then poly d (holes f)-3645602820*(d:ℤ)^2 else 0 := by
  simp only [term,base,sum_sub_distrib,sum_add_distrib]
  have sq := sqsum (fun j => vec x y e (f j))
  cases e <;> simp only [Bool.false_eq_true,ite_false,ite_true,sum_sub_distrib,
    sum_raw,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] <;> linarith only [sq]

theorem poly_fee {d w t : ℤ} (wt : w ≤ t) (td : t ≤ d) :
    w * poly d t ≤ 450000000*d^3 := by
  have a : 0 ≤ (d-t)*(3*d-8*t)^2 := mul_nonneg (sub_nonneg.mpr td) (sq_nonneg _)
  have b : 0 ≤ poly d t := by
    unfold poly
    linarith only [sq_nonneg (7*d-8*t),sq_nonneg d]
  unfold poly at b ⊢
  linarith only [a,mul_le_mul_of_nonneg_right wt b]

theorem poly_pos (d t : ℤ) : 0 ≤ poly d t := by
  unfold poly
  linarith only [sq_nonneg (7*d-8*t),sq_nonneg d]

namespace Layer
variable (L : Layer d)
def width (x : Vertex d) (i : Fin d) := holes (L.wing x i)
def middle (x : Vertex d) (i : Fin d) :=
  if L.on x i then poly d (L.width x i) else 0
def sumWeight := ∑ x, ∑ i, weight (L.tone x) (L.on x i)
def mass := ∑ x, ∑ i, ((L.on x i).toNat:ℤ)

theorem balance (verified : LocalValid) :
    3645602820*(d:ℤ)^2*L.mass ≤
      (d:ℤ)^2*L.sumWeight + (∑ x, ∑ i, L.middle x i) + 54000000000*(d:ℤ)^2*L.activeCount := by
  have row (x : Vertex d) (i : Fin d) : ∑ j, ∑ k, L.score x i j k ≤
      (d:ℤ)^2 * weight (L.tone x) (L.on x i) + L.middle x i -
      3645602820*(d:ℤ)^2*(L.on x i).toNat := by
    have h := sum_term (L.tone x) (L.tone (turn x i)) (L.on x i) (L.wing x i)
    unfold score middle width
    cases u : L.on x i <;> simp [u] at h ⊢ <;> linarith only [h]
  have bd := sum_le_sum (s:=univ) fun x _ => sum_le_sum (s:=univ) fun i _ => row x i
  simp_rw [sum_sub_distrib,sum_add_distrib,←mul_sum] at bd
  unfold mass sumWeight
  linarith only [bd,L.full verified]

#print axioms CubeSquare.Incidence.sqsum
#print axioms CubeSquare.Incidence.sum_term
#print axioms CubeSquare.Incidence.poly_fee
#print axioms CubeSquare.Incidence.Layer.balance
end Layer
end
end CubeSquare.Incidence
