import CubeSquare.Columns
import CubeSquare.Fit
import Mathlib.FieldTheory.Finite.GaloisField

/-! For all large m there is a binary colouring of at most m coordinates
such that every open neighbourhood sees at least m/t³ colours, for any t>1. -/
namespace CubeSquare.Coupon
open Filter Finset
open scoped Classical
noncomputable section
variable {t : ℝ} {a b r k m : ℕ}

theorem ternary (hb : 0<b) (hr : 1≤r) (small : 3^b ≤ 2^a) :
    ∃ L : ℕ, (3^b-1)*L + 1=(3^b)^r ∧ Rich (L*2^a) ((3^b)^r) := by
  let K := GaloisField 3 b
  let _ : Fintype K := Fintype.ofFinite _
  have card : Fintype.card K = 3^b := by
    rw [←Nat.card_eq_fintype_card]
    exact GaloisField.card 3 b hb.ne'
  rw [←card] at small ⊢
  exact concatenate small hr

theorem pick (hb : 0<b) (hr : 1≤r) (small : 3^b ≤ 2^a)
    (close : (2:ℝ)^a < t^2*(3^b-1))
    (lo : t^2 * ((3:ℝ)^b)^r * 2^k ≤ m)
    (hi : (m:ℝ) ≤ t^3 * ((3:ℝ)^b)^r * 2^k) :
    ∃ n c : ℕ, 0<c ∧ n≤m ∧ (m:ℝ)≤t^3*c ∧ Rich n c := by
  obtain ⟨L,e,code⟩ := ternary hb hr small
  have base : 1 ≤ 3^b := Nat.pow_pos (by decide)
  have cast : ((3:ℝ)^b - 1)*(L:ℝ)+1 = ((3:ℝ)^b)^r := by
    have h := congrArg (fun n : ℕ => (n:ℝ)) e
    push_cast [Nat.cast_sub base] at h
    exact h
  have sufficient : (L:ℝ)*2^a ≤ t^2*((3:ℝ)^b)^r := by
    nlinarith only [mul_le_mul_of_nonneg_left close.le (Nat.cast_nonneg (α:=ℝ) L),
      congrArg (fun x => t^2*x) cast,sq_nonneg t]
  refine ⟨L*2^a*2^k,(3^b)^r*2^k,by positivity,?_,?_,rich_scale code k⟩
  · exact_mod_cast (mul_le_mul_of_nonneg_right sufficient (show (0:ℝ) ≤ 2^k by positivity)).trans lo
  · push_cast
    rw [←mul_assoc]
    exact hi

theorem neighbourhoods (ht : 1<t) :
    ∀ᶠ m : ℕ in atTop, ∃ n c : ℕ, 0<c ∧ n≤m ∧ (m:ℝ)≤t^3*c ∧ Rich n c := by
  obtain ⟨a,b,hb,small,nearly,close⟩ := Scales.alphabet ht
  filter_upwards [Scales.fit ht small nearly] with m hm
  obtain ⟨r,k,hr,lo,hi⟩ := hm
  exact pick hb hr small.le close lo hi

#print axioms CubeSquare.Coupon.ternary
#print axioms CubeSquare.Coupon.pick
#print axioms CubeSquare.Coupon.neighbourhoods
end
end CubeSquare.Coupon
