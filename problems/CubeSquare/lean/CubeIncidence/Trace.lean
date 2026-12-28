import CubeIncidence.Faces

/-! Sum the twelve unoriented cells over the whole host cube. The two
directions in each integer table entry give two summands of score. -/
namespace CubeSquare.Incidence
open Finset
open CubeSquare.Flags (Good cyclic_sum rotate_out)
open scoped Classical
noncomputable section

def LocalValid : Prop := ∀ P T X, legal P → legal T → matchesAt P T X → 216000000000 ≤ total P T X

namespace Layer
variable {d : ℕ} (L : Layer d) (i j k : Fin d)

def energy (i j k : Fin d) := ∑ x, L.score x i j k

theorem spot_sum : ∑ x, L.spot x i j k = 2*L.energy i j k := by
  simp_rw [L.spot_eq,sum_add_distrib]
  rw [sum_turn i (fun x => L.score x i j k),two_mul]
  rfl

theorem front_sum :
    ∑ x, (horizontal (L.face x i j) (L.face (turn x k) i j) (L.links x i j k):ℤ) =
    72000000000*((2^d:ℕ):ℤ)+4*L.energy i j k+4*L.energy j k i := by
  simp_rw [L.front,sum_add_distrib]
  rw [sum_turn i (fun x => L.spot x j i k),sum_turn j (fun x => L.spot x j i k),
    sum_turn i (fun x => L.spot (turn x j) i j k),sum_turn j (fun x => L.spot x i j k)]
  simp_rw [fun x => L.spot_comm x j k i,L.spot_sum]
  rw [sum_const,card_univ,card_vertices,nsmul_eq_mul]
  ring

theorem back_sum :
    ∑ x, (horizontal (L.face (turn x k) i j) (L.face x i j) (L.links x i j k):ℤ) =
    72000000000*((2^d:ℕ):ℤ)+4*L.energy i j k+4*L.energy j k i := by
  rw [←L.front_sum i j k,←sum_turn k (fun x =>
    (horizontal (L.face x i j) (L.face (turn x k) i j) (L.links x i j k):ℤ))]
  simp only [turn_twice,L.upper_flip]

theorem upright_sum :
    ∑ x, (transverse (L.face x i j) (L.face (turn x k) i j) (L.links x i j k):ℤ) =
    72000000000*((2^d:ℕ):ℤ)+8*L.energy k i j := by
  simp_rw [L.uprights,sum_add_distrib]
  rw [sum_turn i (fun x => L.spot x k i j),sum_turn j (fun x => L.spot x k i j),
    sum_turn i (fun x => L.spot (turn x j) k j i),sum_turn j (fun x => L.spot x k j i)]
  simp_rw [fun x => L.spot_comm x k i j,L.spot_sum]
  rw [sum_const,card_univ,card_vertices,nsmul_eq_mul]
  ring

def part (x : Vertex d) (i j k : Fin d) := if Good i j k then L.score x i j k else 0

def slice (i j k : Fin d) := ∑ x, L.part x i j k

theorem grouped (verified : LocalValid) : 0 ≤ L.slice i j k + L.slice j k i + L.slice k i j := by
  by_cases g : Good i j k
  · have valid (x : Vertex d) : (216000000000:ℤ) ≤
        total (L.face x i j) (L.face (turn x k) i j) (L.links x i j k) := by
      exact_mod_cast verified _ _ _ (L.face_legal x i j g.1)
        (L.face_legal (turn x k) i j g.1) (L.ok x i j k g.2.2.symm g.2.1)
    have all := sum_le_sum (s:=univ) fun x _ => valid x
    simp only [total,Nat.cast_add,sum_add_distrib,L.front_sum,L.back_sum,L.upright_sum] at all
    rw [sum_const,card_univ,card_vertices,nsmul_eq_mul] at all
    simp only [slice,part,g,g.cycle,g.cycle.cycle,ite_true]
    change 0 ≤ L.energy i j k + L.energy j k i + L.energy k i j
    linarith only [all]
  · have n : ¬Good j k i := fun h => g h.cycle.cycle
    have m : ¬Good k i j := fun h => g h.cycle
    simp [slice,part,g,n,m]

theorem global_nonnegative (verified : LocalValid) : 0 ≤ ∑ x, ∑ i, ∑ j, ∑ k, L.part x i j k := by
  have all := sum_nonneg (s:=univ) fun a _ => sum_nonneg (s:=univ) fun b _ =>
    sum_nonneg (s:=univ) fun c _ => L.grouped a b c verified
  simp_rw [sum_add_distrib] at all
  rw [cyclic_sum (fun a b c => L.slice b c a),cyclic_sum L.slice] at all
  rw [rotate_out]
  change 0 ≤ ∑ i, ∑ j, ∑ k, L.slice i j k
  omega

#print axioms CubeSquare.Incidence.Layer.front_sum
#print axioms CubeSquare.Incidence.Layer.grouped
#print axioms CubeSquare.Incidence.Layer.global_nonnegative
end Layer
end
end CubeSquare.Incidence
