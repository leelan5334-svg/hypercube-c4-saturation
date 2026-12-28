import CubeSquare.Palette
import CubeSquare.Mean
import CubeSquare.Asymptotic

/-! The upper bound in all sufficiently large dimensions. This uses only
the constructions proved here and the pinned Mathlib library. -/
namespace CubeSquare
open Filter Finset SimpleGraph
open scoped Classical Topology
noncomputable section

namespace Coupon

theorem normalize {D C M a ε : ℝ} (close : a≤1+ε/9)
    (size : 1≤C) (loss : D ≤ 3*a*C+2) (large : 39+45*a ≤ ε*C)
    (bound : M ≤ 3/2 * (D/C) + (3/2 + 15/2*(D/C))/C) :
    M ≤ 9/2+ε := by
  have cp : 0<C := by linarith
  have e₁ : D/C ≤ 3*a+2/C := by
    rw [div_le_iff₀ cp,add_mul,div_mul_cancel₀ _ cp.ne']
    exact loss
  have e₂ : D/C ≤ 3*a+2 := by
    have h : 2/C ≤ 2 := (div_le_iff₀ cp).mpr (by linarith)
    linarith
  have err : 3/C + (3/2+15/2*(D/C))/C ≤ ε/2 := by
    rw [←add_div,div_le_iff₀ cp]
    linarith only [e₂,large]
  rw [show (3:ℝ)/C = (3/2)*(2/C) by ring] at err
  linarith only [bound,close,e₁,err]

theorem upper_all (ε : ℝ) (eps : 0<ε) :
    ∀ᶠ d : ℕ in atTop, ∃ M, Realizes d M ∧ (M:ℝ)/2^d ≤ 9/2+ε := by
  obtain ⟨t,tp,lo,hi⟩ := exists_pow_btwn (n:=3) (by decide)
    (show (1:ℝ) < 1+ε/9 by linarith) (by positivity)
  have big : 1<t := by
    by_contra! h
    exact lo.not_ge (pow_le_one₀ tp.le h)
  obtain ⟨start,hstart⟩ := eventually_atTop.1 (neighbourhoods big)
  obtain ⟨cut,hcut⟩ := exists_nat_gt ((39+45*t^3)*t^3/ε)
  filter_upwards [eventually_ge_atTop (3*(start+cut+1))] with d hd
  let m := d/3
  have l : start ≤ m := by unfold m; omega
  have u : cut ≤ m := by unfold m; omega
  obtain ⟨n,c,cp,fit,ratio,code⟩ := hstart m l
  have d3 : 3 ≤ d := by omega
  have fit' : 3*n≤d := by unfold m at fit; omega
  obtain ⟨M,h,bound⟩ := density_cost d3 fit' cp code
  refine ⟨M,h,normalize hi.le (by exact_mod_cast cp) ?_ ?_ bound⟩
  · have rd : (d:ℝ) ≤ 3*(m:ℝ)+2 := by exact_mod_cast (show d ≤ 3*m+2 by unfold m; omega)
    nlinarith only [rd,ratio]
  · have gt := (div_lt_iff₀ eps).mp (hcut.trans_le (show (cut:ℝ)≤m by exact_mod_cast u))
    apply le_of_mul_le_mul_right _ (show 0<t^3 by positivity)
    nlinarith only [gt,mul_le_mul_of_nonneg_right ratio eps.le]

end Coupon

theorem asymptotic_upper (ε : ℝ) (eps : 0<ε) :
    ∀ᶠ d : ℕ in atTop, density d ≤ 9/2+ε := by
  filter_upwards [Coupon.upper_all ε eps] with d h
  obtain ⟨M,m,b⟩ := h
  exact (div_le_div_of_nonneg_right (by exact_mod_cast (is_minimum d).2 M m)
    (by positivity : (0:ℝ)≤2^d)).trans b

theorem envelope (ε : ℝ) (eps : 0<ε) :
    ∀ᶠ d : ℕ in atTop, lowerConstant-ε ≤ density d ∧ density d ≤ 9/2+ε :=
  (density_lower ε eps).and (asymptotic_upper ε eps)

theorem all_large (ε : ℝ) (eps : 0<ε) :
    ∃ D : ℕ, ∀ d ≥ D, ∃ M : ℕ, MinimumAt d M ∧
      (1+2*Real.sqrt 2-ε)*2^d ≤ (M:ℝ) ∧ (M:ℝ) ≤ (9/2+ε)*2^d := by
  obtain ⟨D,h⟩ := eventually_atTop.1 (envelope ε eps)
  refine ⟨D,fun d hd => ⟨_,is_minimum d,?_,?_⟩⟩
  · exact (le_div_iff₀ (by positivity : 0<(2:ℝ)^d)).mp (h d hd).1
  · exact (div_le_iff₀ (by positivity : 0<(2:ℝ)^d)).mp (h d hd).2

#print axioms CubeSquare.Coupon.upper_all
#print axioms CubeSquare.asymptotic_upper
#print axioms CubeSquare.envelope
#print axioms CubeSquare.all_large

end
end CubeSquare
