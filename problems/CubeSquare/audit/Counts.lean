import CubeSquare.Faces
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Basic.Real.Basic

/-! Independent checks on double-counting with weights. These results
are stated separately from the identification of the concrete cube
families and the finite computer certificates. -/
namespace CubeAudit
open Finset
open scoped Classical
noncomputable section

variable {V K I : Type} [Fintype I] [Fintype K]

def meets (S A : Finset V) : ℕ := if ∃ x ∈ S, x ∈ A then 1 else 0

theorem meet_count (S : Finset V) (A : I → Finset V)
    (sep : ∀ i j x, x ∈ A i → x ∈ A j → i=j) :
    ∑ i, meets S (A i) ≤ S.card := by
  let b (i : I) (x : V) : ℕ := if x ∈ A i then 1 else 0
  have atMost (x : V) : ∑ i, b i x ≤ 1 := by
    by_cases h : ∃ i, x ∈ A i
    · obtain ⟨i,u⟩ := h
      have eq : ∑ j, b j x = b i x := by
        apply sum_eq_single_of_mem i (mem_univ _)
        intro j _ ne
        simp [b,show x ∉ A j from fun w => ne (sep _ _ _ w u)]
      simp [eq,b,u]
    · push Not at h
      simp [b,h]
  have cover (i : I) : meets S (A i) ≤ ∑ x ∈ S, b i x := by
    unfold meets
    split
    · rename_i h
      obtain ⟨x,hx,mem⟩ := h
      simpa [b,mem] using single_le_sum (f:=b i) (fun _ _ => Nat.zero_le _) hx
    · exact Nat.zero_le _
  calc
    _ ≤ ∑ i, ∑ x ∈ S, b i x := sum_le_sum fun i _ => cover i
    _ = ∑ x ∈ S, ∑ i, b i x := sum_comm
    _ ≤ ∑ _x ∈ S, 1 := sum_le_sum fun x _ => atMost x
    _ = _ := by simp

theorem rare_round [Nonempty I] (S : K → Finset V) (A : I → Finset V)
    (w : K → ℕ) (b : ℕ) (size : ∀ k, (S k).card ≤ b)
    (sep : ∀ i j x, x ∈ A i → x ∈ A j → i=j) :
    ∃ i, Fintype.card I * (∑ k, w k * meets (S k) (A i)) ≤ b * ∑ k, w k := by
  let hit (i : I) := ∑ k, w k * meets (S k) (A i)
  obtain ⟨i,_,best⟩ := exists_min_image univ hit univ_nonempty
  refine ⟨i,?_⟩
  calc
    _ = ∑ _j : I, hit i := by simp [hit]
    _ ≤ ∑ j, hit j := sum_le_sum fun j hj => best j hj
    _ = ∑ k, w k * ∑ j, meets (S k) (A j) := by
      unfold hit
      rw [sum_comm]
      simp_rw [mul_sum]
    _ ≤ ∑ k, w k * b := sum_le_sum fun k _ =>
        Nat.mul_le_mul_left _ ((meet_count _ _ sep).trans (size k))
    _ = _ := by rw [←sum_mul,mul_comm]

omit [Fintype K] in
theorem neighbour_budget (r : K → ℕ) (s : Finset K) (ceiling : ℕ)
    (small : ∀ k ∈ s, r k ≤ ceiling) :
    2 * ∑ k ∈ s, (r k).choose 2 ≤ ceiling * ∑ k ∈ s, r k := by
  rw [mul_sum,mul_sum]
  refine sum_le_sum fun k hk => ?_
  rw [Nat.choose_two_right]
  have h := Nat.mul_div_le ((r k)*(r k-1)) 2
  exact h.trans (Nat.mul_le_mul (small k hk) (Nat.sub_le _ _))

theorem lift_component (m r g lam X d e : ℝ) (mr : r < m) (rp : 0 < r)
    (mp : 1 < m) (de : 0 ≤ d) (dr : d ≤ r*e)
    (h : (g+lam-1/(2*(1-r/m)))*(r/m)*(d/r) ≤ X)
    (pos : 0 ≤ g+lam) :
    (g+lam)*d/(m-1) ≤ X + d/(2*(m-r)) + (g+lam)*e/(m-1) := by
  have m0 : 0 < m := by linarith
  have u : 0 < m-r := by linarith
  have v : 0 < m-1 := by linarith
  have z : (g+lam-1/(2*(1-r/m)))*(r/m)*(d/r) =
      (g+lam)*d/m-d/(2*(m-r)) := by
    field_simp
  rw [z] at h
  have nonneg : 0 ≤ e := nonneg_of_mul_nonneg_right (de.trans dr) rp
  have w : (g+lam)*d/(m-1) ≤ (g+lam)*d/m+(g+lam)*e/(m-1) := by
    field_simp
    linarith only [mul_le_mul_of_nonneg_left (dr.trans (mul_le_mul_of_nonneg_right mr.le nonneg)) pos]
  linarith only [w,h]

theorem removal (d p q z : ℝ) (dp : 0 ≤ d*p) (large : 0 ≤ d*(p+q)-2*(29/5)*p*q)
    (low : q/2 ≤ z) (high : z ≤ q) :
    (d*(p+q)-2*(29/5)*p*q)/2 ≤ d*p+(d-2*(29/5)*p)*z := by
  rcases le_total 0 (d-2*(29/5)*p) with h|h
  · linarith only [dp,mul_le_mul_of_nonneg_left low h]
  · linarith only [large,mul_le_mul_of_nonpos_left high h]

theorem cancellation (d M P PR PB S SR SB price g a b l k : ℝ)
    (hd : 3 < d)
    (h0 : -(l/2)*(d-1)*M ≤ (d-1)*(d-2)/2*M+2*price)
    (h1 : -(k/2)*((d-1)*(d-2)/2)*P ≤
        3/2*((d-1)*(d-2)*(d-3)/6)*(a*PR-b*PB) -
        (d-2)*(d-3)/2*(g*S/2 + a*SR-3*b*SB/2)-(d-3)*price) :
    g*S ≤ (d-1)*M + a*((d-1)*PR-2*SR)+ b*(3*SB-(d-1)*PB) +
      l*(d-1)/(d-2)*M+k*(d-1)/(d-3)*P := by
  have d3 : 0 < d-3 := by linarith
  have d2 : 0 < d-2 := by linarith
  field_simp
  linarith only [mul_le_mul_of_nonneg_left h0 d3.le,h1]

#print axioms CubeAudit.meet_count
#print axioms CubeAudit.rare_round
#print axioms CubeAudit.neighbour_budget
#print axioms CubeAudit.lift_component
#print axioms CubeAudit.removal
#print axioms CubeAudit.cancellation
end
end CubeAudit
