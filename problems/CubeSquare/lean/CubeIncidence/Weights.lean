import CubeIncidence.Marked

/-! Apply the two endpoint prices at the original low vertex. Every
available side at that vertex receives the same colour. -/
namespace CubeSquare.Incidence
open Finset SimpleGraph Flow Tone
open scoped Classical
noncomputable section
variable {d : ℕ} {G : SimpleGraph (Vertex d)} (b : ℕ) (sat : Saturated G)
variable (G)

def price (x : Vertex d) (a i : Fin d) :=
  weight (paint G b x a) (decide (Chosen G b x i a))

theorem red_price (x : Vertex d) (a i : Fin d) (h : k G b x ≤ 2) :
    price G b x a i = 1467000000*(hit (Side G b x a):ℤ) -
      1134000000*(hit (Chosen G b x i a):ℤ) := by
  by_cases c : Chosen G b x i a
  · have side : Side G b x a := ⟨c.1.path.first,c.1.lowL,c.1.highL⟩
    simp [price,paint,c,side,h,weight,hit]
  by_cases side : Side G b x a <;> simp [price,paint,c,side,h,weight,hit]

theorem blue_price (x : Vertex d) (a i : Fin d) (h : ¬k G b x ≤ 2) :
    price G b x a i = 558000000*(hit (Side G b x a):ℤ) +
      1026000000*(hit (Chosen G b x i a):ℤ) := by
  by_cases c : Chosen G b x i a
  · have side : Side G b x a := ⟨c.1.path.first,c.1.lowL,c.1.highL⟩
    simp [price,paint,c,side,h,weight,hit]
  by_cases side : Side G b x a <;> simp [price,paint,c,side,h,weight,hit]

theorem vertex_price (x : Vertex d) :
    (∑ a, ∑ i, price G b x a i) + 1134000000*(s G b x:ℤ) ≤
    900000000*(d:ℤ)*k G b x + 1134000000*(d:ℤ) := by
  have st : (s G b x:ℤ) ≤ d := by exact_mod_cast row_le G b x
  have dn := Int.natCast_nonneg d
  by_cases small : k G b x ≤ 2
  · simp_rw [fun a i => red_price G b x a i small]
    simp only [sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
      ←mul_sum,←Nat.cast_sum]
    have kk : (k G b x:ℤ) ≤ 2 := by exact_mod_cast small
    unfold s t k
    unfold k at kk
    linarith only [mul_le_mul_of_nonneg_left kk dn]
  simp_rw [fun a i => blue_price G b x a i small]
  simp only [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    ←mul_sum,←Nat.cast_sum]
  have kk : (3:ℤ) ≤ k G b x := by omega
  unfold s t k
  unfold s t at st
  unfold k at kk
  linarith only [mul_le_mul_of_nonneg_left kk dn,st]

variable {G}
theorem total_price :
    ∑ a, (layer sat b a).sumWeight ≤
    900000000*(d:ℤ)*P G b + 1134000000*(loss G b:ℤ) := by
  have swap : (∑ a, (layer sat b a).sumWeight) = ∑ x, ∑ a, ∑ i, price G b x a i := by
    change (∑ a, ∑ x, ∑ i, price G b (turn x a) a i) = _
    rw [sum_comm]
    exact flip_sum (fun x a => ∑ i, price G b x a i)
  rw [swap]
  have h := sum_le_sum (s:=univ) fun x _ => vertex_price G b x
  simp only [sum_add_distrib,←mul_sum,sum_const,card_univ,card_vertices,nsmul_eq_mul,
    ←Nat.cast_sum,sum_k] at h
  have p : (S G b:ℤ)+loss G b=(d:ℤ)*((2^d:ℕ):ℤ) := by exact_mod_cast partition G b
  unfold S at p
  linarith only [h,p]

include sat in
theorem combine (verified : LocalValid) (hd : 0 < d) :
    3645602820*(d:ℤ)*((2^d:ℕ):ℤ) + 450000000*(d:ℤ)*Sharp.R G b ≤
    900000000*(d:ℤ)*Nat.card G.edgeSet + 4779602820*(loss G b:ℤ) +
      54000000000*(P G b:ℤ) := by
  have r := sum_le_sum (s:=univ) fun a _ => (layer sat b a).balance verified
  simp_rw [sum_add_distrib,←mul_sum,sum_mass,sum_active] at r
  have c : 2*(P G b:ℤ)+Q G b+Sharp.R G b=2*(Nat.card G.edgeSet:ℤ) := by
    exact_mod_cast Sharp.exact_cut G b sat.1
  have p : (S G b:ℤ)+loss G b=(d:ℤ)*((2^d:ℕ):ℤ) := by exact_mod_cast partition G b
  apply le_of_mul_le_mul_left _ (show 0 < (d:ℤ)^2 by positivity)
  linarith only [r,middle_sum b sat,mul_le_mul_of_nonneg_left (total_price b sat) (sq_nonneg (d:ℤ)),
    congrArg (fun x => (d:ℤ)^3*x) c,congrArg (fun x => (d:ℤ)^2*x) p]

#print axioms CubeSquare.Incidence.vertex_price
#print axioms CubeSquare.Incidence.total_price
#print axioms CubeSquare.Incidence.combine
end
end CubeSquare.Incidence
