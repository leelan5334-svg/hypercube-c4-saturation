import CubeSquare.Coupon

/-! Passage from a colouring with all colours in every open neighbourhood
to a finite square-saturated subgraph bound. -/
namespace CubeSquare.Coupon
open Finset
open scoped Classical
noncomputable section
variable {I A : Type} [Fintype I] [Fintype A] {d n c : ℕ}

theorem low_weight (e : Label × I ↪ Fin d) (f : (I → Bool) → A)
    (full : Full f) (pos : 0 < Fintype.card A) :
    ∃ z, (Fintype.card A)^2 * (frame e f full z).weight ≤
      (30*d+(6*d+6)*Fintype.card A)*2^d := by
  let := Fintype.card_pos_iff.mp pos
  obtain ⟨z,_,hz⟩ := exists_min_image univ (fun z => (frame e f full z).weight) univ_nonempty
  have avg := sum_le_sum hz
  rw [sum_const,smul_eq_mul,card_univ,Fintype.card_prod,Fintype.card_prod,average] at avg
  refine ⟨z,Nat.le_of_mul_le_mul_left ?_ pos⟩
  nlinarith only [avg]

theorem saturation (hd : 3 ≤ d) (fit : 3*n ≤ d) (pos : 0<c) (code : Rich n c) :
    ∃ M, Realizes d M ∧ 4*c^2*M ≤ (30*d+(6*d+6)*c)*2^d := by
  obtain ⟨I,A,instI,instA,rfl,rfl,f,hf⟩ := code
  have size : Fintype.card (Label × I) ≤ Fintype.card (Fin d) := by
    simpa only [Fintype.card_prod,Label,Fintype.card_fin] using fit
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le size
  obtain ⟨z,w⟩ := low_weight e f hf pos
  have small (a : Label) : 3*((frame e f hf z).block a).card ≤ d := by
    change 3*(dirs e a).card ≤ d
    rw [dirs_card]
    exact fit
  obtain ⟨M,m,h⟩ := (frame e f hf z).balanced_bound hd small
  exact ⟨M,m,by nlinarith only [w,Nat.mul_le_mul_left ((Fintype.card A)^2) h]⟩

theorem density_cost (hd : 3 ≤ d) (fit : 3*n ≤ d) (pos : 0<c) (code : Rich n c) :
    ∃ M, Realizes d M ∧
      (M:ℝ)/2^d ≤ 3/2 * ((d:ℝ)/c) + (3/2+15/2*((d:ℝ)/c))/c := by
  obtain ⟨M,m,b⟩ := saturation hd fit pos code
  refine ⟨M,m,?_⟩
  have real : (4:ℝ)*c^2*M ≤ (30*(d:ℝ)+(6*d+6)*c)*2^d := by exact_mod_cast b
  field_simp
  nlinarith only [real]

#print axioms CubeSquare.Coupon.low_weight
#print axioms CubeSquare.Coupon.saturation
#print axioms CubeSquare.Coupon.density_cost
end
end CubeSquare.Coupon
