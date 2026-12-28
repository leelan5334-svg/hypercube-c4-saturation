import CubeIncidence.Bounds

/-! The minimum in the original graph problem, with an explicit
bound at every d ≥ 310 and lower constant 4.0506698. -/
namespace CubeSquare.Incidence
open SimpleGraph Flow Filter
open scoped Classical Topology
noncomputable section
variable {d M : ℕ}

theorem finite (m : Realizes d M) (hd : 310 ≤ d) :
    20253349*d*2^d ≤ 5000000*(d+468)*M := by
  obtain ⟨G,sat,rfl⟩ := m
  exact graph_bound G sat hd

theorem fraction (m : Realizes d M) (hd : 310 ≤ d) :
    (20253349:ℝ)*d/(5000000*(d+468)) ≤ (M:ℝ)/2^d := by
  have h : (20253349:ℝ)*d*2^d ≤ 5000000*(d+468:ℝ)*M := by
    exact_mod_cast finite m hd
  rw [div_le_div_iff₀ (by positivity) (by positivity),mul_comm (M:ℝ)]
  exact h

theorem above405 (m : Realizes d M) (hd : 2829800 ≤ d) : 81*2^d ≤ 20*M := by
  have h : 5000000*(d+468)*81 ≤ 20*(20253349*d) := by linarith only [hd]
  have step := finite m (le_trans (by decide : 310 ≤ 2829800) hd)
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 5000000*(d+468) by positivity)
  rw [←mul_assoc]
  exact (Nat.mul_le_mul_right (2^d) h).trans (by
    nlinarith only [step])

theorem best_of_two (m : Realizes d M) (hd : 4000 ≤ d) :
    max ((201*(d:ℝ)+1000)/(50*d+1500)) (20253349*d/(5000000*(d+468))) ≤ (M:ℝ)/2^d :=
  max_le (CubeSquare.Sharp.fraction m hd) (fraction m (le_trans (by decide : 310 ≤ 4000) hd))

theorem error (m : Realizes d M) (hd : 310 ≤ d) :
    (20253349:ℝ)/5000000 - 1896/(d+468) ≤ (M:ℝ)/2^d := by
  apply le_trans _ (fraction m hd)
  field_simp; linarith

theorem asymptotic (ε : ℝ) (eps : 0<ε) :
    ∀ᶠ d : ℕ in atTop, ∀ M : ℕ, Realizes d M → (20253349:ℝ)/5000000-ε ≤ (M:ℝ)/2^d := by
  obtain ⟨D,h⟩ := exists_nat_gt (1896/ε)
  filter_upwards [eventually_ge_atTop D,eventually_ge_atTop 310] with d hd big M m
  have small : (1896:ℝ)/(d+468) ≤ ε := by
    rw [div_le_iff₀ (by positivity)]
    have step := (div_lt_iff₀ eps).mp h
    have le : (D:ℝ) ≤ d := by exact_mod_cast hd
    linarith only [step,eps,mul_le_mul_of_nonneg_left le eps.le]
  exact le_trans (sub_le_sub_left small (20253349/5000000)) (error m big)

theorem band (ε : ℝ) (eps : 0<ε) :
    ∀ᶠ d : ℕ in atTop, (20253349:ℝ)/5000000-ε ≤ density d ∧ density d ≤ 9/2+ε := by
  filter_upwards [asymptotic ε eps,asymptotic_upper ε eps] with d lo hi
  exact ⟨lo _ (is_minimum d).1,hi⟩

theorem all_large (ε : ℝ) (eps : 0<ε) :
    ∃ D : ℕ, ∀ d ≥ D, ∃ M : ℕ, MinimumAt d M ∧
      (20253349/5000000-ε)*2^d ≤ (M:ℝ) ∧ (M:ℝ) ≤ (9/2+ε)*2^d := by
  obtain ⟨D,h⟩ := eventually_atTop.1 (band ε eps)
  refine ⟨D,fun d hd => ⟨_,is_minimum d,?_,?_⟩⟩
  · exact (le_div_iff₀ (by positivity : 0<(2:ℝ)^d)).mp (h d hd).1
  · exact (div_le_iff₀ (by positivity : 0<(2:ℝ)^d)).mp (h d hd).2

theorem limit_range {c : ℝ} (t : Tendsto density atTop (𝓝 c)) :
    20253349/5000000 ≤ c ∧ c ≤ 9/2 := by
  refine ⟨?_,(CubeSquare.limit_range t).2⟩
  by_contra! below
  have a := band ((20253349/5000000-c)/2) (by linarith)
  have e := t.eventually (gt_mem_nhds (show c < 20253349/5000000-(20253349/5000000-c)/2 by linarith))
  obtain ⟨d,h,g⟩ := (a.and e).exists
  exact g.not_ge h.1

#print axioms CubeSquare.Incidence.finite
#print axioms CubeSquare.Incidence.above405
#print axioms CubeSquare.Incidence.best_of_two
#print axioms CubeSquare.Incidence.fraction
#print axioms CubeSquare.Incidence.error
#print axioms CubeSquare.Incidence.asymptotic
#print axioms CubeSquare.Incidence.band
#print axioms CubeSquare.Incidence.all_large
#print axioms CubeSquare.Incidence.limit_range

end
end CubeSquare.Incidence
