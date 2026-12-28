import CubeFlags.Energy

/-! The layer with index a consists of the middle edges of the chosen
detours whose first and last steps flip bit a. -/
namespace CubeSquare.Flags
open Finset SimpleGraph Flow
open scoped Classical
noncomputable section
variable {d : ℕ} {G : SimpleGraph (Vertex d)} {b : ℕ} {a i : Fin d} {h : Vertex d}

def Carries (G : SimpleGraph (Vertex d)) (b : ℕ) (a : Fin d) (h : Vertex d) (i : Fin d) :=
  Chosen G b (turn h a) i a

theorem Carries.back (e : Carries G b a h i) : Carries G b a (turn h i) i := by
  unfold Carries at *
  rw [turn_comm h i a]
  exact e.back

theorem Carries.core (e : Carries G b a h i) : Core G b h i := by
  have m := e.1.path.middle
  have p := e.1.highL
  have q := e.1.highR
  rw [turn_twice] at m p
  rw [turn_comm (turn h a) i a,turn_twice] at q
  exact ⟨m,p,q⟩

theorem Carries.low (e : Carries G b a h i) :
    ¬High G b (turn h a) ∧ ¬High G b (turn (turn h i) a) := by
  exact ⟨e.1.lowL,by rw [turn_comm h i a]; exact e.1.lowR⟩

variable (sat : Saturated G) (b)

def projection (sat : Saturated G) (b : ℕ) (a : Fin d) : Layer d where
  on h i := decide (Carries G b a h i)
  reserve h i j := decide (Carries G b j h i)
  flip := by
    intro h i
    exact decide_eq_decide.mpr ⟨fun e => by simpa using e.back,fun e => e.back⟩
  free := by
    intro h i j ne
    simp only [decide_eq_true_eq]
    exact fun e f k l => (free_iff sat.1).mp sat.2.1 h i j ne
      e.core.1 f.core.1 k.core.1 l.core.1
  quiet := by
    intro h i j hh k
    have e := of_decide_eq_true hh
    simp only [decide_eq_false_iff_not]
    exact ⟨fun g => e.low.1 g.core.2.1,fun g => e.low.2 g.core.2.1⟩

theorem bit_hit (P : Prop) [Decidable P] : ind (decide P) = (hit P:ℤ) := by
  by_cases h : P <;> simp [h,ind,hit]

theorem degree (a : Fin d) (h : Vertex d) :
    (projection sat b a).deg h = (t G b (turn h a) a:ℤ) := by
  unfold Layer.deg t
  rw [Nat.cast_sum]
  exact sum_congr rfl fun i _ => bit_hit (Carries G b a h i)

theorem full_mass :
    ∑ a, (projection sat b a).total = (S G b:ℤ) := by
  change (∑ a, ∑ x, (projection sat b a).deg x) = _
  simp_rw [degree]
  rw [sum_comm,Flow.flip_sum (fun x a => (t G b x a:ℤ))]
  simp only [S,s,Nat.cast_sum]

theorem full_reward :
    ∑ a, ∑ x, reward d ((projection sat b a).deg x) =
      ∑ x, ∑ a, reward d (t G b x a) := by
  simp_rw [degree]
  rw [sum_comm]
  exact Flow.flip_sum (fun x a => reward d (t G b x a))

theorem all_width (a : Fin d) (x : Vertex d) (i : Fin d) :
    (projection sat b a).width x i = ∑ j, ind ((projection sat b j).on x i) := by rfl

theorem common_bonus (x : Vertex d) (i : Fin d) :
    ∑ a, ind ((projection sat b a).on x i) * bonus d ((projection sat b a).width x i)
      ≤ 7200*(d:ℤ)^3*(hit (Core G b x i):ℤ) := by
  simp_rw [all_width]
  rw [←sum_mul]
  by_cases h : Core G b x i
  · rw [hit_of h,Nat.cast_one,mul_one]
    apply bonus_bound
    have l (a : Fin d) : ind ((projection sat b a).on x i) ≤ 1 := by
      unfold ind
      split <;> decide
    exact (sum_le_sum (s:=univ) fun a _ => l a).trans (by simp)
  have zero (a : Fin d) : ind ((projection sat b a).on x i) = 0 := by
    have no : ¬Carries G b a x i := fun c => h c.core
    simp [projection,no,ind]
  simp [zero,h]

theorem full_bonus :
    (∑ a, ∑ x, ∑ i, ind ((projection sat b a).on x i) * bonus d ((projection sat b a).width x i))
      ≤ 7200*(d:ℤ)^3*Q G b := by
  rw [sum_comm]
  have switch (x : Vertex d) :
      (∑ a, ∑ i, ind ((projection sat b a).on x i) * bonus d ((projection sat b a).width x i)) =
      ∑ i, ∑ a, ind ((projection sat b a).on x i) * bonus d ((projection sat b a).width x i) :=
    sum_comm
  simp_rw [switch]
  have bound := sum_le_sum (s:=univ) fun x _ => sum_le_sum (s:=univ) fun i _ =>
    common_bonus b sat x i
  simp_rw [←mul_sum] at bound
  simpa only [Q,q,Nat.cast_sum] using bound

include sat in
theorem projected :
    rate d * (S G b:ℤ) ≤ (∑ x, ∑ a, reward d (t G b x a)) + 7200*(d:ℤ)^3*Q G b := by
  have bound := sum_le_sum (s:=univ) fun a _ => (projection sat b a).energy
  rw [←mul_sum,full_mass,sum_add_distrib,full_reward] at bound
  exact bound.trans (add_le_add_right (full_bonus b sat) _)

#print axioms CubeSquare.Flags.Carries.core
#print axioms CubeSquare.Flags.full_mass
#print axioms CubeSquare.Flags.full_bonus
#print axioms CubeSquare.Flags.projected
end
end CubeSquare.Flags
