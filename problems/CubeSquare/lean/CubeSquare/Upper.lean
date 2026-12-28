import CubeSquare.Bound
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Positivity

/-! Uniform upper bounds from three blocks whose lengths may differ. -/
namespace CubeSquare
noncomputable section
variable {d R : ℕ}

def scale (d : ℕ) := 2 ^ ((d+3)/3).log2

theorem scale_bounds (h : 9 ≤ d) :
    3 ≤ scale d ∧ 3*scale d ≤ d+3 ∧ d+3 < 6*scale d := by
  unfold scale
  have low := Nat.log2_self_le (n:=(d+3)/3) (by omega)
  have high := Nat.lt_log2_self (n:=(d+3)/3)
  rw [pow_succ] at high
  have step : 2 ≤ ((d+3)/3).log2 := by
    by_contra! e
    have := (Nat.log2_lt (n:=(d+3)/3) (by omega)).mp e
    omega
  have base : 2^2 ≤ 2^(((d+3)/3).log2) := Nat.pow_le_pow_right (by decide) step
  omega

theorem scaled_construction (big : 9 ≤ d) :
    ∃ M, Realizes d M ∧
      8*(scale d)^2*M ≤ (24*d+43*(scale d)^2)*2^d := by
  let k := ((d+3)/3).log2
  let r := scale d
  have h : 2^k=r := rfl
  have h' : 2^(k+1)=2*r := by rw [pow_succ,h,mul_comm]
  obtain ⟨p,l,u⟩ := scale_bounds big
  change 3 ≤ r at p
  change 3*r ≤ d+3 at l
  change d+3 < 6*r at u
  have step (w : ℕ) (a : (d+3)*w ≤ 25*r)
      (key : ∃ M, Realizes d M ∧ 8*r^2*M ≤ (24*d+18*r^2+(d+3)*w*r)*2^d) :
      ∃ M, Realizes d M ∧ 8*r^2*M ≤ (24*d+43*r^2)*2^d := by
    obtain ⟨M,m,b⟩ := key
    refine ⟨M,m,b.trans (Nat.mul_le_mul_right _ ?_)⟩
    nlinarith only [Nat.mul_le_mul_right r a]
  by_cases low : d+3 < 4*r
  · apply step 6 (by omega)
    exact prescribed h h h p le_rfl le_rfl (by omega) (.inl rfl) (.inl rfl) (by simp)
  by_cases mid : d+3 < 5*r
  · apply step 5 (by omega)
    exact prescribed h h h' p le_rfl (by omega) (by omega) (.inl rfl) (.inr rfl)
      (by simp [show 2*r≠r by omega])
  apply step 4 (by omega)
  exact prescribed h h' h' p (by omega) (by omega) (by omega) (.inr rfl) (.inr rfl)
    (by simp [show 2*r≠r by omega])

theorem explicit_upper (big : 765 ≤ d) :
    ∃ M, Realizes d M ∧ 2*M ≤ 11*2^d := by
  obtain ⟨M,m,h⟩ := scaled_construction (d:=d) (by omega)
  refine ⟨M,m,?_⟩
  have lo : 8 ≤ ((d+3)/3).log2 := by
    by_contra! small
    have := (Nat.log2_lt (n:=(d+3)/3) (by omega)).mp small
    omega
  have r : 256 ≤ scale d := Nat.pow_le_pow_right (n:=2) (by decide) lo
  have hi := (scale_bounds (d:=d) (by omega)).2.2
  have error : 24*d ≤ (scale d)^2 := by
    nlinarith only [Nat.mul_le_mul_left 24 hi.le,Nat.mul_le_mul_left (scale d) r,r]
  have mul : 8*(scale d)^2*M ≤ 44*(scale d)^2*2^d := by
    refine h.trans (Nat.mul_le_mul_right _ ?_)
    nlinarith only [error]
  have pos : 0 < scale d := by omega
  refine Nat.le_of_mul_le_mul_left ?_ (show 0 < 4*(scale d)^2 by positivity)
  nlinarith only [mul]

theorem construction_solved : ConstructionTarget := by
  refine ⟨1/2,by norm_num,765,?_⟩
  intro d hd
  obtain ⟨M,h,b⟩ := explicit_upper hd
  refine ⟨M,h,?_⟩
  have e : 2*(M:ℝ) ≤ 11*2^d := by exact_mod_cast b
  linarith

theorem equal_blocks {k : ℕ} (hk : 2 ≤ k) (hd : d+3=3*2^k) :
    ∃ M, Realizes d M ∧ 2 * 2^k * M ≤ (9 * 2^k + 18) * 2^d := by
  have h : 3 ≤ 2^k := le_trans (show 3≤2^2 by decide) (Nat.pow_le_pow_right (by decide) hk)
  have z : 2^k = 2^k := rfl
  obtain ⟨M,m,e⟩ := prescribed (d:=d) (w:=6) z z z h le_rfl le_rfl (by omega)
    (.inl rfl) (.inl rfl) (by simp)
  refine ⟨M,m,?_⟩
  refine Nat.le_of_mul_le_mul_left ?_ (show 0 < 4*2^k by positivity)
  have q := Nat.mul_le_mul_right (2^d) (show 24*d ≤ 72*2^k by omega)
  rw [hd] at e
  nlinarith only [e,q]

#print axioms CubeSquare.scale_bounds
#print axioms CubeSquare.scaled_construction
#print axioms CubeSquare.explicit_upper
#print axioms CubeSquare.construction_solved
#print axioms CubeSquare.equal_blocks

end
end CubeSquare
