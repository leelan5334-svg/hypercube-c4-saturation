import CubeSquare.Lower
import CubeSquare.Upper

/-! A numerical error term, an asymptotic lower bound and a constraint on
any putative limit. The existence of a limit is not assumed in the bounds. -/
namespace CubeSquare
open SimpleGraph Finset Filter
open scoped Classical Topology
noncomputable section
variable {d M b : ℕ}

theorem minimum_exists (d : ℕ) : ∃ M, MinimumAt d M := by
  have free : Free (⊥ : SimpleGraph (Vertex d)) := by
    intro _ _ _ _ _ _ h
    exact h.elim
  obtain ⟨F,_,sat⟩ := complete_free bot_le free
  have e : ∃ M, Realizes d M := ⟨_,F,sat,rfl⟩
  exact ⟨Nat.find e,Nat.find_spec e,fun _ r => Nat.find_min' e r⟩

def minimum (d : ℕ) := Classical.choose (minimum_exists d)

theorem is_minimum (d : ℕ) : MinimumAt d (minimum d) :=
  Classical.choose_spec (minimum_exists d)

theorem minimum_unique (m : MinimumAt d M) : M=minimum d :=
  le_antisymm (m.2 _ (is_minimum d).1) ((is_minimum d).2 _ m.1)

def density (d : ℕ) : ℝ := (minimum d:ℝ) / 2^d

theorem target_iff : LimitTarget ↔ ∃ c, Tendsto density atTop (𝓝 c) := by
  constructor
  · rintro ⟨s,h,c,t⟩
    have e : s=minimum := funext fun d => minimum_unique (h d)
    subst s
    exact ⟨c,t⟩
  · rintro ⟨c,h⟩
    exact ⟨minimum,is_minimum,c,h⟩

theorem lower_error (m : Realizes d M) (hb : 1 ≤ b) (large : b^2 ≤ d) :
    lowerConstant - 202/((b:ℝ)+50) ≤ (M:ℝ)/2^d := by
  have bd : b ≤ d := le_trans (by nlinarith : b ≤ b^2) large
  have hd : 0 < d := by omega
  have dpos : 0 < (d:ℝ) := by exact_mod_cast hd
  have rb : (b:ℝ) ≤ d := by exact_mod_cast bd
  have r2 : (b:ℝ)^2 ≤ d := by exact_mod_cast large
  have h : 2*(b:ℝ)+4*(b:ℝ)^2+4*d ≤ 10*d := by linarith
  have hi : (b:ℝ)*d + (lowerConstant+1)*(2*b+4*(b:ℝ)^2+4*d) ≤ (b+50:ℝ)*d := by
    nlinarith only [h,mul_le_mul_of_nonneg_right (show lowerConstant+1 ≤ 5 by
      linarith only [lower_range.2]) (show 0 ≤ 2*(b:ℝ)+4*(b:ℝ)^2+4*d by positivity)]
  have lo : (lowerConstant*(b+50:ℝ)-202)*d ≤ (b:ℝ)*(lowerConstant*d-2) := by
    nlinarith only [rb,mul_le_mul_of_nonneg_right lower_range.2.le dpos.le]
  have res := (mul_le_mul_of_nonneg_right lo (show 0 ≤ (2:ℝ)^d by positivity)).trans
    ((lower_finite m hd b).trans (mul_le_mul_of_nonneg_right hi (Nat.cast_nonneg (α:=ℝ) M)))
  rw [le_div_iff₀ (by positivity : 0 < (2:ℝ)^d)]
  field_simp
  apply le_of_mul_le_mul_left _ dpos
  nlinarith only [res]

theorem asymptotic_lower (ε : ℝ) (positive : 0 < ε) :
    ∀ᶠ d : ℕ in atTop, ∀ M : ℕ, Realizes d M → lowerConstant-ε ≤ (M:ℝ)/2^d := by
  obtain ⟨b,hb⟩ := exists_nat_gt (202/ε)
  have pos : 0 < (b:ℝ) := lt_trans (by positivity) hb
  have bpos : 1 ≤ b := Nat.one_le_iff_ne_zero.mpr (by exact_mod_cast pos.ne')
  have small : 202/((b:ℝ)+50) ≤ ε := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith only [(div_lt_iff₀ positive).mp hb,positive]
  filter_upwards [eventually_ge_atTop (b^2)] with d hd M m
  exact le_trans (sub_le_sub_left small lowerConstant) (lower_error m bpos hd)

theorem density_lower (ε : ℝ) (positive : 0 < ε) :
    ∀ᶠ d : ℕ in atTop, lowerConstant-ε ≤ density d := by
  filter_upwards [asymptotic_lower ε positive] with d hd
  exact hd _ (is_minimum d).1

theorem equal_block_density {k : ℕ} (hk : 2 ≤ k) (hd : d+3 = 3*2^k) :
    density d ≤ 9/2 + 9/(2:ℝ)^k := by
  obtain ⟨M,m,e⟩ := equal_blocks hk hd
  have r := le_trans (Nat.mul_le_mul_left (2*2^k) ((is_minimum d).2 _ m)) e
  have cast : 2*(2:ℝ)^k*minimum d ≤ (9*(2:ℝ)^k+18)*2^d := by exact_mod_cast r
  unfold density
  field_simp
  nlinarith only [cast]

theorem limit_range {c : ℝ} (t : Tendsto density atTop (𝓝 c)) :
    lowerConstant ≤ c ∧ c ≤ 9/2 := by
  constructor
  · by_contra! below
    have a := density_lower ((lowerConstant-c)/2) (by linarith)
    have e := t.eventually (gt_mem_nhds (show c < lowerConstant-(lowerConstant-c)/2 by linarith))
    obtain ⟨d,h,g⟩ := (a.and e).exists
    exact g.not_ge h
  · by_contra! above
    let δ := (c-9/2)/2
    have pos : 0 < δ := by unfold δ; linarith
    have a := t.eventually (lt_mem_nhds (show 9/2+δ < c by unfold δ; linarith))
    obtain ⟨D,hD⟩ := eventually_atTop.1 a
    obtain ⟨n,hn⟩ := exists_nat_gt (9/δ)
    let k := D+n+2
    have hk : 2 ≤ k := by unfold k; omega
    have pk : k < 2^k := Nat.lt_two_pow_self
    let d := 3*2^k-3
    have eq : d+3=3*2^k := by unfold d; omega
    have big : D ≤ d := by unfold k at *; omega
    have small : 9/(2:ℝ)^k < δ := by
      rw [div_lt_iff₀ (by positivity)]
      have cast : (n:ℝ) ≤ 2^k := by exact_mod_cast (show n ≤ 2^k by unfold k at *; omega)
      exact lt_of_lt_of_le (by simpa [mul_comm] using (div_lt_iff₀ pos).mp hn)
        (mul_le_mul_of_nonneg_left cast pos.le)
    have u := equal_block_density hk eq
    have v : 9/2+δ < density d := hD d big
    linarith

#print axioms CubeSquare.is_minimum
#print axioms CubeSquare.target_iff
#print axioms CubeSquare.lower_error
#print axioms CubeSquare.asymptotic_lower
#print axioms CubeSquare.limit_range

end
end CubeSquare
