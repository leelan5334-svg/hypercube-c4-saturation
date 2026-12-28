import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A one-sided comparison of powers of two and three. This multiplicative
Euclidean argument does not use a theorem on gaps between primes. -/
namespace CubeSquare.Scales
noncomputable section
variable {a b l n : ℕ} {t r s : ℝ}

theorem unequal (h : 0 < a) (b : ℕ) : (2:ℝ)^a ≠ 3^b := by
  have ev : Even ((2:ℕ)^a) := Even.pow_of_ne_zero (by decide) h.ne'
  have od : Odd ((3:ℕ)^b) := Odd.pow (by decide : Odd (3:ℕ))
  intro eq
  have e : (2:ℕ)^a = 3^b := by exact_mod_cast eq
  rw [e] at ev
  exact Nat.not_even_iff_odd.mpr od ev

def Up (l : ℕ) (r : ℝ) : Prop :=
  1<r ∧ ∃ a b : ℕ, 0<a ∧ l≤b ∧ r=(2:ℝ)^a/3^b

def Down (s : ℝ) : Prop :=
  1<s ∧ ∃ a b : ℕ, s=(3:ℝ)^b/2^a

theorem initial (l : ℕ) : ∃ r, Up l r := by
  obtain ⟨a,h⟩ := pow_unbounded_of_one_lt ((3:ℝ)^l) (by norm_num : (1:ℝ)<2)
  have pos : 0<a := by
    by_contra! e
    rw [show a=0 by omega,pow_zero] at h
    exact h.not_ge (one_le_pow₀ (by norm_num))
  exact ⟨_,(one_lt_div (by positivity)).mpr h,a,l,pos,le_rfl,rfl⟩

theorem quotient (u : Up l r) (v : Down s) (n : ℕ) :
    ∃ a b : ℕ, 0<a ∧ l≤b ∧ r/s^n=(2:ℝ)^a/3^b := by
  obtain ⟨_,a,b,ha,hb,rfl⟩ := u
  obtain ⟨_,i,j,rfl⟩ := v
  refine ⟨a+i*n,b+j*n,by omega,by omega,?_⟩
  rw [div_pow,pow_add,pow_add,pow_mul,pow_mul]
  field_simp

theorem split_ratio (u : Up l r) (v : Down s) : Up l (r/s) ∨ Down (s/r) := by
  obtain ⟨a,b,p,h,e⟩ := quotient u v 1
  rw [pow_one] at e
  have ne : r/s ≠ 1 := by
    rw [e]
    exact fun eq => unequal p b ((div_eq_one_iff_eq (by positivity)).mp eq)
  rcases lt_or_gt_of_ne ne with lt|gt
  · right
    have pos : 0 < s := lt_trans zero_lt_one v.1
    have rp : 0 < r := lt_trans zero_lt_one u.1
    refine ⟨(one_lt_div rp).mpr ((div_lt_one pos).mp lt),a,b,?_⟩
    rw [←inv_div, e,inv_div]
  · exact .inl ⟨gt,a,b,p,h,e⟩

theorem near (l : ℕ) (ht : 1<t) : ∃ r, Up l r ∧ r<t := by
  obtain ⟨r₀,u₀⟩ := initial l
  by_contra! none
  have down_bound (s : ℝ) (v : Down s) : t ≤ s := by
    obtain ⟨n,lo,hi⟩ := exists_nat_pow_near u₀.1.le v.1
    obtain ⟨a,b,p,h,e⟩ := quotient u₀ v n
    have sp : 0<s^n := pow_pos (lt_trans zero_lt_one v.1) _
    have diff : r₀/s^n≠1 := by
      rw [e]
      exact fun eq => unequal p b ((div_eq_one_iff_eq (by positivity)).mp eq)
    have up : Up l (r₀/s^n) :=
      ⟨lt_of_le_of_ne ((one_le_div sp).mpr lo) (Ne.symm diff),a,b,p,h,e⟩
    exact (none _ up).trans ((div_lt_iff₀ sp).mpr (by simpa only [pow_succ'] using hi)).le
  have growth (n : ℕ) (r s : ℝ) (u : Up l r) (v : Down s) : t^n ≤ r*s := by
    induction n generalizing r s with
    | zero =>
      rw [pow_zero]
      exact one_le_mul_of_one_le_of_one_le u.1.le v.1.le
    | succ n ih =>
      rw [pow_succ]
      have tp := lt_trans zero_lt_one ht
      rcases split_ratio u v with nextU|nextV
      · have step := mul_le_mul (ih _ _ nextU v) (down_bound s v) tp.le
          (zero_le_one.trans (one_le_mul_of_one_le_of_one_le nextU.1.le v.1.le))
        rw [div_mul_cancel₀ _ (lt_trans zero_lt_one v.1).ne'] at step
        exact step
      · have step := mul_le_mul (ih _ _ u nextV) (none _ u) tp.le
          (zero_le_one.trans (one_le_mul_of_one_le_of_one_le u.1.le nextV.1.le))
        rw [mul_div_cancel₀ _ (lt_trans zero_lt_one u.1).ne',mul_comm s r] at step
        exact step
  have v₀ : Down (3:ℝ) := ⟨by norm_num,0,1,by norm_num⟩
  obtain ⟨n,h⟩ := pow_unbounded_of_one_lt (r₀*3) ht
  exact h.not_ge (growth n _ _ u₀ v₀)

theorem alphabet (ht : 1<t) :
    ∃ a b : ℕ, 0 < b ∧ 3^b < 2^a ∧
      (2:ℝ)^a < t*3^b ∧ (2:ℝ)^a < t^2*(3^b-1) := by
  have pos : 0 < t-1 := by linarith
  obtain ⟨l,hl⟩ := pow_unbounded_of_one_lt (t/(t-1)) (by norm_num : (1:ℝ)<3)
  obtain ⟨r,u,small⟩ := near (l+1) ht
  obtain ⟨big,a,b,_,hb,rfl⟩ := u
  have step : (3:ℝ)^l ≤ 3^b := pow_le_pow_right₀ (by norm_num) (by omega)
  have power : 0 < (3:ℝ)^b := by positivity
  have qlt := (one_lt_div power).mp big
  have bound := (div_lt_iff₀ power).mp small
  have aux : (3:ℝ)^b < t*(3^b-1) := by
    nlinarith only [(div_lt_iff₀ pos).mp (hl.trans_le step)]
  refine ⟨a,b,by omega,by exact_mod_cast qlt,bound,?_⟩
  exact bound.trans (by rw [sq,mul_assoc]; exact mul_lt_mul_of_pos_left aux (by linarith))
    
#print axioms CubeSquare.Scales.alphabet
#print axioms CubeSquare.Scales.near
end
end CubeSquare.Scales
