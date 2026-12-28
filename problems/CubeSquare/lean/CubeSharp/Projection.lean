import CubeSharp.Polynomial

/-! Sum the common width once for every layer using a given middle edge. -/
namespace CubeSquare.Sharp
open Finset SimpleGraph Flow
open CubeSquare.Flags (projection Carries degree full_mass all_width ind ind_nonneg)
open scoped Classical
noncomputable section
variable {d : ℕ} {G : SimpleGraph (Vertex d)} (b : ℕ) (sat : Saturated G)

theorem full_reward :
    ∑ a, ∑ x, reward d ((projection sat b a).deg x) =
      ∑ x, ∑ a, reward d (t G b x a) := by
  simp_rw [Flags.degree]
  rw [sum_comm]
  exact Flow.flip_sum (fun x a => reward d (t G b x a))

theorem common_bonus (x : Vertex d) (i : Fin d) :
    (∑ a, ind ((projection sat b a).on x i) * bonus d ((projection sat b a).width x i)) +
      39015*(d:ℤ)^2*((hit (Core G b x i):ℤ)*radial G b x)
      ≤ 1170450*(d:ℤ)^3*(hit (Core G b x i):ℤ) := by
  simp_rw [all_width]
  rw [←sum_mul]
  by_cases h : Core G b x i
  · rw [hit_of h,Nat.cast_one,mul_one,one_mul]
    exact spare (Int.natCast_nonneg d) (sum_nonneg fun _ _ => ind_nonneg _) (width_le G b sat x i)
  have zero (a : Fin d) : ind ((projection sat b a).on x i) = 0 := by
    have no : ¬Carries G b a x i := fun c => h c.core
    simp [projection,no,ind]
  simp [zero,h]

theorem full_bonus :
    (∑ a, ∑ x, ∑ i, ind ((projection sat b a).on x i) * bonus d ((projection sat b a).width x i))
      + 39015*(d:ℤ)^2*Zm G b ≤ 1170450*(d:ℤ)^3*Q G b := by
  rw [sum_comm]
  have switch (x : Vertex d) :
      (∑ a, ∑ i, ind ((projection sat b a).on x i) * bonus d ((projection sat b a).width x i)) =
      ∑ i, ∑ a, ind ((projection sat b a).on x i) * bonus d ((projection sat b a).width x i) :=
    sum_comm
  simp_rw [switch]
  have bound := sum_le_sum (s:=univ) fun x _ => sum_le_sum (s:=univ) fun i _ =>
    common_bonus b sat x i
  simp_rw [sum_add_distrib,←mul_sum,←sum_mul] at bound
  simpa only [Zm,Q,q,Nat.cast_sum] using bound

include sat in
theorem projected :
    rate d * (S G b:ℤ) + 39015*(d:ℤ)^2*Zm G b ≤ (∑ x, ∑ a, reward d (t G b x a)) + 1170450*(d:ℤ)^3*Q G b := by
  have bound := sum_le_sum (s:=univ) fun a _ => energy (projection sat b a)
  rw [←mul_sum,full_mass,sum_add_distrib,full_reward] at bound
  linarith only [bound,full_bonus b sat]

#print axioms CubeSquare.Sharp.full_bonus
#print axioms CubeSquare.Sharp.projected
end
end CubeSquare.Sharp
