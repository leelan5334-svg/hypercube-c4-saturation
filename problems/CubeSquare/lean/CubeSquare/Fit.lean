import CubeSquare.NearbyPowers

/-! Fitting the binary lift into every sufficiently large length. -/
namespace CubeSquare.Scales
open Filter
open scoped Classical
noncomputable section
variable {t u : ℝ} {a b : ℕ}

theorem steps (ht : 1<t) (hu : 1<u) (ut : u<t)
    {C m : ℝ} (pos : 0<m) (lo : m<C) (hi : C≤2*m)
    {R : ℕ} (enough : 2*t^2 < u^R) :
    ∃ r : ℕ, 1≤r ∧ r≤R ∧ t^2*C ≤ m*u^r ∧ m*u^r ≤ t^3*C := by
  have ep : 0 < C := pos.trans lo
  have start : m < t^2*C := by
    exact lo.trans_le (le_mul_of_one_le_left ep.le (one_le_pow₀ ht.le))
  let ok (j : ℕ) := t^2*C ≤ m*u^j
  have last : ok R := by
    unfold ok
    exact (mul_le_mul_of_nonneg_left hi (sq_nonneg t)).trans
      (by nlinarith only [mul_le_mul_of_nonneg_left enough.le pos.le])
  have found : ∃ j, ok j := ⟨R,last⟩
  let r := Nat.find found
  have member : ok r := Nat.find_spec found
  have positive : 1 ≤ r := by
    by_contra! z
    have eq : r=0 := by omega
    rw [eq] at member
    exact start.not_ge (by simpa [ok] using member)
  refine ⟨r,positive,Nat.find_min' found last,member,?_⟩
  have prev : m*u^(r-1) < t^2*C :=
    lt_of_not_ge (Nat.find_min found (m:=r-1) (show r-1<r by omega))
  calc
    m*u^r = (m*u^(r-1))*u := by rw [mul_assoc,←pow_succ,Nat.sub_add_cancel positive]
    _ ≤ (t^2*C)*t := mul_le_mul prev.le ut.le (by linarith) (by positivity)
    _ = _ := by ring

theorem fit (ht : 1<t) (h : 3^b < 2^a) (small : (2:ℝ)^a < t*3^b) :
    ∀ᶠ m : ℕ in atTop, ∃ r k : ℕ, 1 ≤ r ∧
      t^2 * ((3:ℝ)^b)^r * 2^k ≤ m ∧ (m:ℝ) ≤ t^3 * ((3:ℝ)^b)^r * 2^k := by
  let u := (2:ℝ)^a/3^b
  have hu : 1<u := (one_lt_div (by positivity)).mpr (by exact_mod_cast h)
  have ut : u<t := (div_lt_iff₀ (by positivity)).mpr small
  obtain ⟨R,hr⟩ := pow_unbounded_of_one_lt (2*t^2) hu
  filter_upwards [eventually_ge_atTop (2^(a*R):ℕ)] with m hm
  let l := m.log2+1
  have mpos : 0<m := lt_of_lt_of_le (by positivity) hm
  have low : m<2^l := Nat.lt_log2_self
  have high : 2^l≤2*m := by
    unfold l
    rw [pow_succ,mul_comm]
    exact Nat.mul_le_mul_left 2 (Nat.log2_self_le mpos.ne')
  obtain ⟨r,pr,rr,lo,hi⟩ := steps ht hu ut (C:=(2:ℝ)^l) (m:=m)
    (by exact_mod_cast mpos) (by exact_mod_cast low) (by exact_mod_cast high) hr
  have ar : a*r≤l := by
    by_contra! e
    have er := e.trans_le (Nat.mul_le_mul_left a rr)
    exact low.not_ge ((Nat.pow_le_pow_right (by decide : 0<2) er.le).trans hm)
  let k := l-a*r
  have id : ((3:ℝ)^b)^r * 2^k * u^r = 2^l := by
    have e : l=k+a*r := (Nat.sub_add_cancel ar).symm
    unfold u
    rw [div_pow,←pow_mul (2:ℝ) a r]
    calc
      _ = (2:ℝ)^k * 2^(a*r) := by field_simp
      _ = _ := by rw [←pow_add,←e]
  refine ⟨r,k,pr,?_,?_⟩
  · apply le_of_mul_le_mul_right _ (pow_pos (lt_trans zero_lt_one hu) r)
    rw [←id] at lo
    nlinarith only [lo]
  · apply le_of_mul_le_mul_right _ (pow_pos (lt_trans zero_lt_one hu) r)
    rw [←id] at hi
    nlinarith only [hi]

#print axioms CubeSquare.Scales.steps
#print axioms CubeSquare.Scales.fit
end
end CubeSquare.Scales
