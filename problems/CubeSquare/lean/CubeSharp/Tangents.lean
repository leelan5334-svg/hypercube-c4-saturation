import CubeSharp.Projection

/-! The number of high neighbours is integral. Use one tangent for at
most two neighbours, the other for three or more. -/
namespace CubeSquare.Sharp
open Flow SimpleGraph Finset
open scoped Classical
noncomputable section
variable {d : ℕ} (G : SimpleGraph (Vertex d)) (b : ℕ)

def paid (x : Vertex d) (a : Fin d) :=
  reward d (t G b x a) + 39015*(d:ℤ)^2*saving G b x a

theorem tangent (x : Vertex d) (a : Fin d) :
    paid G b x a ≤ 3706425*(d:ℤ)^3*hit (Side G b x a) - 2731050*(d:ℤ)^2*t G b x a ∧
    paid G b x a ≤ 1473900*(d:ℤ)^3*hit (Side G b x a) + 2601000*(d:ℤ)^2*t G b x a := by
  unfold paid saving flank
  by_cases h : Side G b x a
  · rw [hit_of h,Nat.cast_one,mul_one,mul_one,one_mul]
    have u : (t G b x a:ℤ) ≤ q G b (turn x a) := by exact_mod_cast to_core G b x a
    exact ⟨half (by positivity) (by positivity) u,third (by positivity) (by positivity) u⟩
  rw [miss_of h,only_side G b _ _ h]; simp [reward]

theorem integer_budget (hd : 4000 ≤ d) (x : Vertex d) :
    (∑ a, paid G b x a) + 2731050*(d:ℤ)^2*s G b x +
      70227000*(d:ℤ)^2 + 2106810*(d:ℤ)^3*hit (High G b x) ≤
    2340900*(d:ℤ)^3*k G b x + 35113500*(d:ℤ)^2*k G b x + 2731050*(d:ℤ)^3 := by
  have big : (4000:ℤ) ≤ d := by exact_mod_cast hd
  have sd : (s G b x:ℤ) ≤ d := by exact_mod_cast row_le G b x
  have u := sum_le_sum (s:=univ) fun a _ => (tangent G b x a).1
  rw [sum_sub_distrib,←mul_sum,←mul_sum,←Nat.cast_sum,←Nat.cast_sum] at u
  change _ ≤ 3706425*(d:ℤ)^3*k G b x - 2731050*(d:ℤ)^2*s G b x at u
  by_cases hi : High G b x
  · have hk : k G b x = 0 := sum_eq_zero fun a _ => miss_of fun h => h.2.1 hi
    rw [hit_of hi,Nat.cast_one,mul_one,hk,Nat.cast_zero]
    rw [hk,Nat.cast_zero] at u
    linarith only [u,mul_le_mul_of_nonneg_right big (sq_nonneg (d:ℤ)),sq_nonneg (d:ℤ)]
  rw [miss_of hi,Nat.cast_zero,mul_zero]
  by_cases small : k G b x ≤ 2
  · have kk : (k G b x:ℤ) ≤ 2 := by exact_mod_cast small
    have c : 0 ≤ 1365525*(d:ℤ)^3 - 35113500*(d:ℤ)^2 := by
      linarith only [mul_le_mul_of_nonneg_right big (sq_nonneg (d:ℤ)),sq_nonneg (d:ℤ)]
    linarith only [u,mul_le_mul_of_nonneg_left kk c]
  have v := sum_le_sum (s:=univ) fun a _ => (tangent G b x a).2
  rw [sum_add_distrib,←mul_sum,←mul_sum,←Nat.cast_sum,←Nat.cast_sum] at v
  change _ ≤ 1473900*(d:ℤ)^3*k G b x + 2601000*(d:ℤ)^2*s G b x at v
  have c : (3:ℤ) ≤ k G b x := by exact_mod_cast (show 3≤k G b x by omega)
  linarith only [v,mul_le_mul_of_nonneg_left c (show 0≤(d:ℤ)^3 by positivity),
    mul_le_mul_of_nonneg_left sd (sq_nonneg (d:ℤ)),mul_le_mul_of_nonneg_left c (sq_nonneg (d:ℤ)),
    sq_nonneg (d:ℤ)]

theorem total_reward (hd : 4000 ≤ d) :
    (∑ x, ∑ a, reward d (t G b x a)) + 39015*(d:ℤ)^2*Zs G b +
      70227000*(d:ℤ)^2*((2^d:ℕ):ℤ) + 2106810*(d:ℤ)^3*bigCount G b ≤
    2340900*(d:ℤ)^3*P G b + 35113500*(d:ℤ)^2*P G b +
      2731050*(d:ℤ)^2*loss G b := by
  have u := sum_le_sum (s:=univ) fun x _ => integer_budget G b hd x
  simp only [paid,sum_add_distrib,←mul_sum,saving_sum,sum_const,nsmul_eq_mul,card_univ,
    card_vertices,←Nat.cast_sum,sum_k] at u
  have eq : (S G b:ℤ) + loss G b = d*((2^d:ℕ):ℤ) := by exact_mod_cast partition G b
  unfold S at eq
  unfold bigCount
  linarith only [u,congrArg (fun y => 2731050*(d:ℤ)^2*y) eq]

theorem integer_lower (sat : Saturated G) (hd : 4000 ≤ d) :
    1206*(d:ℤ)*((2^d:ℕ):ℤ) + 150*(d:ℤ)*R G b + 5*(Zs G b + Zm G b) +
      9000*((2^d:ℕ):ℤ) + 270*(d:ℤ)*bigCount G b ≤
    300*(d:ℤ)*Nat.card G.edgeSet + 1556*(loss G b:ℤ) + 4500*(P G b:ℤ) + 3000*((2^d:ℕ):ℤ) := by
  have p := projected b sat
  unfold rate at p
  have n : (S G b:ℤ) + loss G b = d*((2^d:ℕ):ℤ) := by exact_mod_cast partition G b
  have q : 2*(P G b:ℤ)+Q G b+R G b = 2*(Nat.card G.edgeSet:ℤ) := by
    exact_mod_cast exact_cut G b sat.1
  have pos : 0 < (d:ℤ) := by omega
  apply le_of_mul_le_mul_left _ (show 0 < (d:ℤ)^2 by positivity)
  have term := congrArg (fun x : ℤ => (d:ℤ)^3*x) q
  have e : (S G b:ℤ) ≤ d*((2^d:ℕ):ℤ) := by exact_mod_cast total_le G b
  linarith only [p,total_reward G b hd,term,mul_le_mul_of_nonneg_right e pos.le,
    congrArg (fun y => (d:ℤ)^2*y) n]

#print axioms CubeSquare.Sharp.integer_lower
#print axioms CubeSquare.Sharp.integer_budget
#print axioms CubeSquare.Sharp.total_reward
end
end CubeSquare.Sharp
