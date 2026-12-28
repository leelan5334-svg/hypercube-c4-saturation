import CubeSharp.Tangents

/-! A lower bound with an inverse-dimensional error. -/
namespace CubeSquare.Sharp
open SimpleGraph Flow Filter
open scoped Classical Topology
noncomputable section
variable {d M : ℕ}

theorem finite (m : Realizes d M) (hd : 4000 ≤ d) :
    (201*d+1000)*2^d ≤ (50*d+1500)*M := by
  obtain ⟨G,sat,rfl⟩ := m
  let b := d/21
  have hb : 189 ≤ b := by unfold b; omega
  have small : 1556*(2*(b:ℤ)+1) ≤ 150*(d:ℤ) := by unfold b; omega
  have loss_est : (loss G b:ℤ) ≤ (2*(b:ℤ)+1)*R G b + 2*(d:ℤ)*bigCount G b := by
    exact_mod_cast loss_bound G b sat
  have cut : 2*(P G b:ℤ)+Q G b+R G b = 2*(Nat.card G.edgeSet:ℤ) := by
    exact_mod_cast exact_cut G b sat.1
  have result : (201*(d:ℤ)+1000)*((2^d:ℕ):ℤ) ≤ (50*(d:ℤ)+1500)*Nat.card G.edgeSet := by
    linarith only [integer_lower G b sat hd,recovery G b hb,loss_est,cut,
      mul_le_mul_of_nonneg_right small (Int.natCast_nonneg (R G b)),Int.natCast_nonneg (R G b)]
  exact_mod_cast result

theorem four (m : Realizes d M) (hd : 5000 ≤ d) : 4*2^d ≤ M := by
  have h : (50*d+1500)*4 ≤ 201*d+1000 := by linarith only [hd]
  have step := finite m (le_trans (by decide : 4000 ≤ 5000) hd)
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 50*d+1500 by positivity)
  rw [←mul_assoc]
  exact (Nat.mul_le_mul_right (2^d) h).trans step

theorem fraction (m : Realizes d M) (hd : 4000 ≤ d) :
    (201*(d:ℝ)+1000)/(50*d+1500) ≤ (M:ℝ)/2^d := by
  have h : (201*(d:ℝ)+1000)*2^d ≤ (50*(d:ℝ)+1500)*M := by
    exact_mod_cast finite m hd
  rw [div_le_div_iff₀ (by positivity) (by positivity),mul_comm (M:ℝ)]
  exact h

theorem error (m : Realizes d M) (hd : 4000 ≤ d) :
    (201:ℝ)/50 - 503/(5*(d+30)) ≤ (M:ℝ)/2^d := by
  apply le_trans _ (fraction m hd)
  apply le_of_eq
  field_simp
  ring

theorem asymptotic (ε : ℝ) (eps : 0<ε) :
    ∀ᶠ d : ℕ in atTop, ∀ M : ℕ, Realizes d M → (201:ℝ)/50-ε ≤ (M:ℝ)/2^d := by
  obtain ⟨D,h⟩ := exists_nat_gt (503/(5*ε))
  filter_upwards [eventually_ge_atTop D,eventually_ge_atTop 4000] with d hd big M m
  have small : (503:ℝ)/(5*(d+30)) ≤ ε := by
    rw [div_le_iff₀ (by positivity)]
    have step := (div_lt_iff₀ (by positivity : 0 < 5*ε)).mp h
    have le : (D:ℝ) ≤ d := by exact_mod_cast hd
    linarith only [step,eps,mul_le_mul_of_nonneg_left le eps.le]
  exact le_trans (sub_le_sub_left small (201/50)) (error m big)

theorem band (ε : ℝ) (eps : 0<ε) :
    ∀ᶠ d : ℕ in atTop, (201:ℝ)/50-ε ≤ density d ∧ density d ≤ 9/2+ε := by
  filter_upwards [asymptotic ε eps,asymptotic_upper ε eps] with d lo hi
  exact ⟨lo _ (is_minimum d).1,hi⟩

theorem all_large (ε : ℝ) (eps : 0<ε) :
    ∃ D : ℕ, ∀ d ≥ D, ∃ M : ℕ, MinimumAt d M ∧
      (201/50-ε)*2^d ≤ (M:ℝ) ∧ (M:ℝ) ≤ (9/2+ε)*2^d := by
  obtain ⟨D,h⟩ := eventually_atTop.1 (band ε eps)
  refine ⟨D,fun d hd => ⟨_,is_minimum d,?_,?_⟩⟩
  · exact (le_div_iff₀ (by positivity : 0<(2:ℝ)^d)).mp (h d hd).1
  · exact (div_le_iff₀ (by positivity : 0<(2:ℝ)^d)).mp (h d hd).2

theorem limit_range {c : ℝ} (t : Tendsto density atTop (𝓝 c)) :
    201/50 ≤ c ∧ c ≤ 9/2 := by
  refine ⟨?_,(CubeSquare.limit_range t).2⟩
  by_contra! below
  have a := band ((201/50-c)/2) (by linarith)
  have e := t.eventually (gt_mem_nhds (show c < 201/50-(201/50-c)/2 by linarith))
  obtain ⟨d,h,g⟩ := (a.and e).exists
  exact g.not_ge h.1

#print axioms CubeSquare.Sharp.finite
#print axioms CubeSquare.Sharp.four
#print axioms CubeSquare.Sharp.fraction
#print axioms CubeSquare.Sharp.error
#print axioms CubeSquare.Sharp.asymptotic
#print axioms CubeSquare.Sharp.band
#print axioms CubeSquare.Sharp.all_large
#print axioms CubeSquare.Sharp.limit_range

end
end CubeSquare.Sharp
