import CubeFlags.Tangents
import CubeSquare.Uniform

/-! The three-dimensional certificate improves the lower constant to 401/100. -/
namespace CubeSquare.Flags
open SimpleGraph Flow Filter
open scoped Classical Topology
noncomputable section
variable {d b M : ℕ}

theorem finite (m : Realizes d M) (hd : 0<d) (b : ℕ) :
    401*b*d*2^d ≤ (100*b*d+511*(2*b+4*b^2+4*d))*M + 1410*b*2^d := by
  obtain ⟨G,sat,rfl⟩ := m
  have c := integer_lower G b sat
  have w : (b:ℤ)*loss G b ≤ (2*b+4*(b:ℤ)^2+4*d)*Nat.card G.edgeSet := by
    exact_mod_cast loss_bound G b sat
  have goal : 401*(b:ℤ)*d*((2^d:ℕ):ℤ) ≤
      (100*(b:ℤ)*d + 511*(2*b+4*(b:ℤ)^2+4*d))*Nat.card G.edgeSet + 1410*b*((2^d:ℕ):ℤ) := by
    have pos : 0 < (d:ℤ) := by exact_mod_cast hd
    apply le_of_mul_le_mul_left _ pos
    linarith only [mul_le_mul_of_nonneg_left c (Int.natCast_nonneg b),
      mul_le_mul_of_nonneg_left w pos.le]
  exact_mod_cast goal

theorem four (m : Realizes d M) (hd : 267398900 ≤ d) : 4*2^d ≤ M := by
  have step := finite m (by omega) 16352
  let K := 100*16352*d+511*(2*16352+4*16352^2+4*d)
  have h : 4*K+1410*16352 ≤ 401*16352*d := by unfold K; omega
  have kp : 0<K := by unfold K; omega
  refine Nat.le_of_mul_le_mul_left ?_ kp
  change _ ≤ K*M+_ at step
  nlinarith only [step,Nat.mul_le_mul_right (2^d) h]

theorem fraction (m : Realizes d M) (hd : 0<d) (hb : 0<b) :
    ((401:ℝ)/100-(141/10)/d) / (1+511/100*(2+4*b+4*d/(b:ℝ))/d) ≤ (M:ℝ)/2^d := by
  have h : 401*(b:ℝ)*d*2^d ≤
      (100*(b:ℝ)*d+511*(2*b+4*(b:ℝ)^2+4*d))*M+1410*b*2^d := by
    exact_mod_cast finite m hd b
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  field_simp
  linarith only [h]

theorem error (m : Realizes d M) (hb : 1 ≤ b) (large : b^2 ≤ d) :
    (401:ℝ)/100-220/b ≤ (M:ℝ)/2^d := by
  have bd : b ≤ d := le_trans (by nlinarith : b ≤ b^2) large
  have hd : 0 < d := by omega
  have rb : (b:ℝ) ≤ d := by exact_mod_cast bd
  have bpos : 0<(b:ℝ) := by exact_mod_cast hb
  have dpos : 0<(d:ℝ) := by exact_mod_cast hd
  have r2 : (b:ℝ)^2 ≤ d := by exact_mod_cast large
  have h : 2*(b:ℝ)+4*(b:ℝ)^2+4*d ≤ 10*d := by linarith
  have step : 401*(b:ℝ)*d*2^d ≤
      (100*(b:ℝ)*d+511*(2*b+4*(b:ℝ)^2+4*d))*M+1410*b*2^d := by
    exact_mod_cast finite m hd b
  have simple : (401*(b:ℝ)-1410)*2^d ≤ (100*(b:ℝ)+5110)*M := by
    apply le_of_mul_le_mul_left _ dpos
    linarith only [step,mul_le_mul_of_nonneg_right rb (show (0:ℝ)≤2^d by positivity),
      mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α:=ℝ) M)]
  rw [mul_comm (100*(b:ℝ)+5110)] at simple
  have simp' := (div_le_div_iff₀ (by positivity : (0:ℝ)<100*(b:ℝ)+5110)
    (by positivity : (0:ℝ)<2^d)).mpr simple
  refine le_trans ?_ simp'
  field_simp
  linarith only [bpos]

theorem asymptotic (ε : ℝ) (eps : 0<ε) :
    ∀ᶠ d : ℕ in atTop, ∀ M : ℕ, Realizes d M → (401:ℝ)/100-ε ≤ (M:ℝ)/2^d := by
  obtain ⟨b,hb⟩ := exists_nat_gt (220/ε)
  have pos : 0<(b:ℝ) := lt_trans (by positivity) hb
  have bp : 1 ≤ b := Nat.one_le_iff_ne_zero.mpr (by exact_mod_cast pos.ne')
  have small : 220/(b:ℝ) ≤ ε := (div_le_iff₀ pos).mpr (by linarith only [(div_lt_iff₀ eps).mp hb])
  filter_upwards [eventually_ge_atTop (b^2)] with d hd M m
  exact le_trans (sub_le_sub_left small (401/100)) (error m bp hd)

theorem band (ε : ℝ) (eps : 0<ε) :
    ∀ᶠ d : ℕ in atTop, (401:ℝ)/100-ε ≤ density d ∧ density d ≤ 9/2+ε := by
  filter_upwards [asymptotic ε eps,asymptotic_upper ε eps] with d lo hi
  exact ⟨lo _ (is_minimum d).1,hi⟩

theorem all_large (ε : ℝ) (eps : 0<ε) :
    ∃ D : ℕ, ∀ d ≥ D, ∃ M : ℕ, MinimumAt d M ∧
      (401/100-ε)*2^d ≤ (M:ℝ) ∧ (M:ℝ) ≤ (9/2+ε)*2^d := by
  obtain ⟨D,h⟩ := eventually_atTop.1 (band ε eps)
  refine ⟨D,fun d hd => ⟨_,is_minimum d,?_,?_⟩⟩
  · exact (le_div_iff₀ (by positivity : 0<(2:ℝ)^d)).mp (h d hd).1
  · exact (div_le_iff₀ (by positivity : 0<(2:ℝ)^d)).mp (h d hd).2

theorem limit_range {c : ℝ} (t : Tendsto density atTop (𝓝 c)) :
    401/100 ≤ c ∧ c ≤ 9/2 := by
  refine ⟨?_,(CubeSquare.limit_range t).2⟩
  by_contra! below
  have a := band ((401/100-c)/2) (by linarith)
  have e := t.eventually (gt_mem_nhds (show c < 401/100-(401/100-c)/2 by linarith))
  obtain ⟨d,h,g⟩ := (a.and e).exists
  exact g.not_ge h.1

#print axioms CubeSquare.Flags.finite
#print axioms CubeSquare.Flags.four
#print axioms CubeSquare.Flags.fraction
#print axioms CubeSquare.Flags.error
#print axioms CubeSquare.Flags.asymptotic
#print axioms CubeSquare.Flags.band
#print axioms CubeSquare.Flags.all_large
#print axioms CubeSquare.Flags.limit_range

end
end CubeSquare.Flags
