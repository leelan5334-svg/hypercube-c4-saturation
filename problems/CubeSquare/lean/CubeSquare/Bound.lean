import CubeSquare.Ledger
import CubeSquare.Perfect

/-! Finite edge bounds. All estimates up to the final normalization are in naturals. -/
namespace CubeSquare
open Finset SimpleGraph
open scoped Classical
noncomputable section

theorem three_sum (f : Label → ℕ) : ∑ a, f a = f 0 + f 1 + f 2 := by
  rw [show (univ : Finset Label) = {0,1,2} by decide]
  simp [add_assoc]

namespace Frame
variable {d R : ℕ} (B : Frame d) (perf : B.Perfect)
include perf

theorem direct_bound (large : ∀ a, 2 ≤ (B.extDirs a).card) :
    ∃ M, Realizes d M ∧ 4*M ≤ 4*d*B.overlaps + 9*2^d + (d+3)*(∑ a, B.centers a) := by
  obtain ⟨T⟩ := B.painting_exists
  obtain ⟨F,ext,sat⟩ := complete_free T.seed_le T.seed_free
  have bound := T.budget perf ext sat large
  have eq (a : Label) :
      (4 * (B.block a).card + (B.extDirs a).card + 6) * B.centers a =
      3*2^d + (d+3) * B.centers a := by
    rw [←B.center_mass perf a]
    have := B.ext_card a
    nlinarith only [congrArg (fun n => n*B.centers a) this]
  simp_rw [eq] at bound
  rw [sum_add_distrib,sum_const,smul_eq_mul,card_univ,←mul_sum] at bound
  rw [show Fintype.card Label=3 by decide] at bound
  exact ⟨_,⟨F,sat,rfl⟩,by nlinarith only [bound]⟩

theorem overlap_scaled (lo : ∀ a, R ≤ (B.block a).card+1) :
    R^2 * B.overlaps ≤ 3 * 2^d := by
  have pair (a b : Label) (ne : a≠b) : R^2 * B.pairs a b ≤ 2^d := by
    rw [pow_two]
    calc
      _ ≤ ((B.block b).card+1) * ((B.block a).card+1) * B.pairs a b :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul (lo b) (lo a))
      _ = _ := by rw [mul_assoc,B.pair_mass perf ne,B.center_mass perf]
  have h := Nat.mul_le_mul_left (R^2) B.overlap_bound
  rw [mul_add,mul_add] at h
  have h₁ := pair 0 1 (by decide)
  have h₂ := pair 0 2 (by decide)
  have h₃ := pair 1 2 (by decide)
  omega

theorem finite_bound (large : ∀ a, 2 ≤ (B.extDirs a).card)
    (lo : ∀ a, R ≤ (B.block a).card+1) {w : ℕ}
    (mass : 2*R * ∑ a, B.centers a = w*2^d) :
    ∃ M, Realizes d M ∧ 8*R^2*M ≤ (24*d + 18*R^2 + (d+3)*w*R)*2^d := by
  obtain ⟨M,h,e⟩ := B.direct_bound perf large
  refine ⟨M,h,?_⟩
  have l := Nat.mul_le_mul_left (2*R^2) e
  have o := Nat.mul_le_mul_left (8*d) (B.overlap_scaled perf lo)
  have m := congrArg (fun y => (d+3)*R*y) mass
  nlinarith only [l,o,m]

end Frame

theorem prescribed {d k l n R u v w : ℕ}
    (hr : 2^k=R) (hl : 2^l=u) (hn : 2^n=v)
    (p : 3 ≤ R) (lu : R ≤ u) (lv : R ≤ v) (size : R+u+v ≤ d+3)
    (wu : u=R ∨ u=2*R) (wv : v=R ∨ v=2*R)
    (W : w = 2 + (if u=R then 2 else 1) + (if v=R then 2 else 1)) :
    ∃ M, Realizes d M ∧ 8*R^2*M ≤ (24*d + 18*R^2 + (d+3)*w*R)*2^d := by
  let m (a : Label) := if a=0 then k else if a=1 then l else n
  have h₀ : 2^(m 0)=R := hr
  have h₁ : 2^(m 1)=u := hl
  have h₂ : 2^(m 2)=v := hn
  have sz : ∑ a, (2^(m a)-1) ≤ d := by
    rw [three_sum,h₀,h₁,h₂]
    omega
  obtain ⟨B,perf,e⟩ := Binary.exists_frame m sz
  have c₀ := (e 0).trans h₀
  have c₁ := (e 1).trans h₁
  have c₂ := (e 2).trans h₂
  have cases : ∀ a : Label, a=0 ∨ a=1 ∨ a=2 := by decide
  have ext (a : Label) : 2 ≤ (B.extDirs a).card := by
    have := B.ext_card a
    rcases cases a with rfl|rfl|rfl <;> omega
  have lo (a : Label) : R ≤ (B.block a).card+1 := by
    rcases cases a with rfl|rfl|rfl <;> omega
  apply B.finite_bound perf ext lo
  have m₀ := B.center_mass perf 0
  have m₁ := B.center_mass perf 1
  have m₂ := B.center_mass perf 2
  rw [c₀] at m₀
  rw [c₁] at m₁
  rw [c₂] at m₂
  rw [three_sum,W]
  have part {z c : ℕ} (alt : z=R ∨ z=2*R) (wz : z*c=2^d) :
      2*R*c = (if z=R then 2 else 1)*2^d := by
    split
    · next he => rw [he] at wz; rw [mul_assoc,wz]
    · next he => rw [alt.resolve_left he] at wz; rw [wz,one_mul]
  have d₁ := part wu m₁
  have d₂ := part wv m₂
  nlinarith only [m₀,d₁,d₂]

#print axioms CubeSquare.Frame.direct_bound
#print axioms CubeSquare.Frame.finite_bound
#print axioms CubeSquare.prescribed
end
end CubeSquare
