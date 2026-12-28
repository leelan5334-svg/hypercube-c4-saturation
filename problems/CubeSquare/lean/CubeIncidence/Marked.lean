import CubeIncidence.Quadratic

/-! We work on the middle-edge copy, translating every layer by its
own side direction. This keeps all copies of a middle edge aligned. -/
namespace CubeSquare.Incidence
open Finset SimpleGraph Flow Tone
open CubeSquare.Flags (Carries projection)
open scoped Classical
noncomputable section
variable {d : ℕ} {G : SimpleGraph (Vertex d)} (b : ℕ) (sat : Saturated G)

def paint (G : SimpleGraph (Vertex d)) (b : ℕ) (x : Vertex d) (a : Fin d) :=
  if Side G b x a then if k G b x ≤ 2 then red else blue else grey

theorem paint_live (x : Vertex d) (a : Fin d) :
    live (paint G b x a) = decide (Side G b x a) := by
  unfold paint
  split_ifs <;> simp_all [live]

def layer (sat : Saturated G) (b : ℕ) (a : Fin d) : Layer d where
  tone h := paint G b (turn h a) a
  on := (projection sat b a).on
  flip := (projection sat b a).flip
  free := (projection sat b a).free
  ends := by
    intro h i c
    have e : Carries G b a h i := of_decide_eq_true c
    rw [paint_live,decide_eq_true_eq]
    exact ⟨e.1.path.first,e.1.lowL,e.1.highL⟩

theorem to_hit (R : Prop) [Decidable R] : (decide R).toNat = hit R := by
  by_cases h : R <;> simp [hit,h]

theorem active (a : Fin d) (x : Vertex d) :
    (live ((layer sat b a).tone x)).toNat = hit (Side G b (turn x a) a) := by
  simp only [layer,paint_live,to_hit]

theorem mass_eq (a : Fin d) :
    (layer sat b a).mass = (projection sat b a).total := by
  refine sum_congr rfl fun x _ => sum_congr rfl fun i _ => ?_
  change (((projection sat b a).on x i).toNat:ℤ) = Flags.ind ((projection sat b a).on x i)
  cases (projection sat b a).on x i <;> rfl

theorem sum_mass :
    ∑ a, (layer sat b a).mass = (S G b:ℤ) := by
  simp_rw [mass_eq]
  exact Flags.full_mass b sat

theorem sum_active :
    ∑ a, (layer sat b a).activeCount = (P G b:ℤ) := by
  unfold Layer.activeCount
  simp_rw [active]
  rw [sum_comm,flip_sum (fun x a => (hit (Side G b x a):ℤ))]
  simp only [←Nat.cast_sum,←sum_k G b]
  rfl

theorem quiet (a : Fin d) (h : Vertex d) (low : ¬High G b h) :
    live ((layer sat b a).tone h) = false := by
  have no : ¬ Side G b (turn h a) a := fun p => low (by simpa using p.2.2)
  simp [layer,paint,no,live]

def mult (G : SimpleGraph (Vertex d)) (b : ℕ) (h : Vertex d) (i : Fin d) : ℤ :=
  ∑ a, (hit (Carries G b a h i):ℤ)

theorem width_lower (a : Fin d) (h : Vertex d) (i : Fin d) :
    mult G b h i ≤ (layer sat b a).width h i := by
  unfold mult Layer.width holes
  refine sum_le_sum fun j _ => ?_
  by_cases u : Carries G b j h i
  · rw [hit_of u]
    simp [Layer.wing,Wing.hole,quiet b sat a _ u.low.1,quiet b sat a _ u.low.2]
  rw [miss_of u,Nat.cast_zero]
  exact Int.natCast_nonneg _

theorem width_upper (a : Fin d) (h : Vertex d) (i : Fin d) :
    (layer sat b a).width h i ≤ (d:ℤ) := by
  have z (v : Bool) : (v.toNat:ℤ) ≤ 1 := by cases v <;> decide
  unfold Layer.width holes
  exact (sum_le_sum (s:=univ) (fun _ _ => z _)).trans (by simp)

theorem middle_at (a : Fin d) (h : Vertex d) (i : Fin d) :
    mult G b h i * (layer sat b a).middle h i ≤ 450000000*(d:ℤ)^3 * hit (Carries G b a h i) := by
  unfold Layer.middle
  change mult G b h i * (if decide (Carries G b a h i) then _ else _) ≤ _
  by_cases w : Carries G b a h i
  · rw [hit_of w,ite_eq_left (decide_eq_true w),Nat.cast_one,mul_one]
    exact poly_fee (width_lower b sat a h i) (width_upper b sat a h i)
  simp [w,hit]

theorem middle_root (h : Vertex d) (i : Fin d) :
    ∑ a, (layer sat b a).middle h i ≤ 450000000*(d:ℤ)^3 * hit (Core G b h i) := by
  by_cases nz : ∃ a, Carries G b a h i
  · obtain ⟨a,c⟩ := nz
    have one : (hit (Carries G b a h i):ℤ) ≤ mult G b h i := by
      exact single_le_sum (f:=fun j => (hit (Carries G b j h i):ℤ))
        (fun _ _ => Int.natCast_nonneg _) (mem_univ a)
    rw [hit_of c,Nat.cast_one] at one
    rw [hit_of c.core,Nat.cast_one,mul_one]
    apply le_of_mul_le_mul_left _ (show 0 < mult G b h i by omega)
    have r := sum_le_sum (s:=univ) fun j _ => middle_at b sat j h i
    rw [←mul_sum,←mul_sum,mul_comm (450000000*(d:ℤ)^3)] at r
    exact r
  push Not at nz
  have zero (j : Fin d) : (layer sat b j).middle h i = 0 := by
    simp [Layer.middle,layer,projection,nz j]
  simp only [zero,sum_const_zero]
  positivity

theorem middle_sum :
    (∑ a, ∑ x, ∑ i, (layer sat b a).middle x i) ≤ 450000000*(d:ℤ)^3*Q G b := by
  rw [sum_comm]
  have mv (x : Vertex d) :
      (∑ a, ∑ i, (layer sat b a).middle x i) = ∑ i, ∑ a, (layer sat b a).middle x i := sum_comm
  simp_rw [mv]
  have bnd := sum_le_sum (s:=univ) fun x _ => sum_le_sum (s:=univ) fun i _ =>
    middle_root b sat x i
  simp_rw [←mul_sum] at bnd
  simpa only [Q,q,Nat.cast_sum] using bnd

#print axioms CubeSquare.Incidence.sum_mass
#print axioms CubeSquare.Incidence.sum_active
#print axioms CubeSquare.Incidence.width_lower
#print axioms CubeSquare.Incidence.middle_sum
end
end CubeSquare.Incidence
