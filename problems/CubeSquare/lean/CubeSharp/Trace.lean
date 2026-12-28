import CubeSharp.Local

/-! We use the earlier projection, tag definition and rotation lemmas.
Repeated positions are charged separately for present and absent roots. -/
namespace CubeSquare.Sharp
open Finset hiding diag
open CubeSquare.Flags (Layer Good cyclic_sum rotate_out ind ind_nonneg diag relax_local)
open scoped Classical
noncomputable section
variable {d : ℕ} (L : Layer d) (x : Vertex d) (i j k : Fin d)

def score : ℤ :=
  if L.on x i then H (L.tag x i j) (L.tag x i k)
  else absent (L.on x j) (L.on (turn x i) j) (L.on (turn x j) i)
              (L.on x k) (L.on (turn x i) k) (L.on (turn x k) i)

def basic : ℤ :=
  cell (L.on x i)
    (L.on x j) (L.on (turn x i) j) (L.on (turn x j) i)
    (L.on (turn x j) k) (L.on (turn (turn x i) j) k)
    (L.on x k) (L.on (turn x i) k) (L.on (turn x k) i)
    (L.on (turn x k) j) (L.on (turn (turn x i) k) j)

theorem basic_le : basic L x i j k ≤ score L x i j k := by
  unfold basic cell score Layer.tag
  split
  · rw [←relax_local _ _ _ _ _ _ (L.allowed x i j k),
        ←relax_local _ _ _ _ _ _ (L.allowed x i k j)]
    exact floor_le _ _ _ _
  · exact le_rfl

theorem strip_eq :
    strip (L.four x i j k) (L.four x j k i) (L.four x k i j) =
      basic L x i j k + basic L (turn x j) i j k +
      basic L (turn x k) i j k + basic L (turn (turn x j) k) i j k := by
  simp only [strip,Layer.four,basic,L.flip,L.flip2,L.flip3,turn_twice,Layer.cancel2,Layer.cancel3]
  simp only [turn_comm]

def part (x : Vertex d) (i j k : Fin d) :=
  if Good i j k then score L x i j k else 0

def slice (i j k : Fin d) := ∑ x, part L x i j k

theorem copies :
    ∑ x, strip (L.four x i j k) (L.four x j k i) (L.four x k i j) =
      4 * ∑ x, basic L x i j k := by
  simp_rw [strip_eq L,sum_add_distrib]
  rw [sum_turn j (fun x => basic L x i j k),sum_turn k (fun x => basic L x i j k),
    sum_turn j (fun x => basic L (turn x k) i j k),sum_turn k (fun x => basic L x i j k)]
  ring

theorem grouped :
    0 ≤ slice L i j k + slice L j k i + slice L k i j := by
  by_cases g : Good i j k
  · have cube (x : Vertex d) := local_nonnegative _ _ _ (L.valid_here x i j k g.1 g.2.1 g.2.2)
    have all := sum_nonneg (s:=univ) fun x _ => cube x
    rw [sum_add_distrib,sum_add_distrib,copies L,copies L,copies L] at all
    simp only [slice,part,g,g.cycle,g.cycle.cycle,ite_true]
    have h (a b c : Fin d) : ∑ x, basic L x a b c ≤ ∑ x, score L x a b c :=
      sum_le_sum fun x _ => basic_le L x a b c
    linarith only [all,h i j k,h j k i,h k i j]
  · have n : ¬Good j k i := fun h => g h.cycle.cycle
    have m : ¬Good k i j := fun h => g h.cycle
    simp [slice,part,g,n,m]

theorem global_nonnegative : 0 ≤ ∑ x, ∑ i, ∑ j, ∑ k, part L x i j k := by
  have all := sum_nonneg (s:=univ) fun a _ => sum_nonneg (s:=univ) fun b _ =>
    sum_nonneg (s:=univ) fun c _ => grouped L a b c
  simp_rw [sum_add_distrib] at all
  rw [cyclic_sum (fun a b c => slice L b c a),cyclic_sum (slice L)] at all
  rw [rotate_out]
  change 0 ≤ ∑ i, ∑ j, ∑ k, slice L i j k
  omega


def scoreRow (x : Vertex d) (i : Fin d) := ∑ j, ∑ k, score L x i j k

def rebate (x : Vertex d) (i j k : Fin d) :=
  4000000*ind (L.on x i)*(diag i j+diag j k+diag k i)

theorem rebate_total : (∑ x, ∑ i, ∑ j, ∑ k, rebate L x i j k) = 12000000*d*L.total := by
  unfold rebate
  have row (y : Vertex d) (u : Fin d) :
      (∑ j, ∑ k, 4000000*ind (L.on y u)*(diag u j+diag j k+diag k u)) =
      12000000*d*ind (L.on y u) := by
    simp_rw [←mul_sum]
    rw [Flags.repetitions]
    ring
  simp_rw [row,←mul_sum]
  rfl

theorem add_diagonals : part L x i j k + rebate L x i j k ≤ score L x i j k + 170*L.fee x i j k := by
  by_cases good : Good i j k
  · rw [part,ite_eq_left good]
    have r : rebate L x i j k = 0 := by simp [rebate,diag,good.1,good.2.1,good.2.2]
    rw [r,add_zero]
    exact le_add_of_nonneg_right (mul_nonneg (by decide : (0:ℤ) ≤ 170) (L.fee_nonneg x i j k))
  rw [part,ite_eq_right good]
  by_cases e : L.on x i=true
  · rw [score,ite_eq_left e]
    have h := H_min (L.tag x i j) (L.tag x i k)
    have reps : (1:ℤ) ≤ diag i j+diag j k+diag k i := by
      unfold Good at good
      unfold diag
      split_ifs <;> first | decide | tauto
    have extra : 0 ≤ (if j=k then ind (L.on (turn x j) i) else 0) := by
      split; exact ind_nonneg _; exact le_rfl
    simp only [Layer.fee,rebate,ind,ite_true,e] at *
    linarith only [h,reps,extra]
  have n : L.on x i=false := by simpa using e
  rw [show rebate L x i j k = 0 from by simp [rebate,n,ind],add_zero]
  by_cases eq : j=k
  · subst k
    have h := absent_lower (L.on x j) (L.on (turn x i) j) (L.on (turn x j) i)
    rw [score,ite_eq_right e,Layer.fee,ind,ite_eq_right e,ite_eq_left rfl,ind]
    linarith only [h]
  have zero : score L x i j k=0 := by
    have choices : i=j ∨ k=i := by unfold Good at good; tauto
    rcases choices with rfl|rfl <;> simp [score,n,absent,L.flip,z]
  rw [zero,zero_add]
  exact mul_nonneg (by decide : (0:ℤ) ≤ 170) (L.fee_nonneg x i j k)

theorem score_bound :
    0 ≤ (∑ x, ∑ i, scoreRow L x i) + 23409000*d*L.total := by
  have all := sum_le_sum (s:=univ) fun x _ => sum_le_sum (s:=univ) fun i _ =>
    sum_le_sum (s:=univ) fun j _ => sum_le_sum (s:=univ) fun k _ => add_diagonals L x i j k
  simp_rw [sum_add_distrib] at all
  rw [rebate_total] at all
  simp_rw [←mul_sum] at all
  rw [L.fee_total] at all
  have pos : 0 ≤ L.total :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => ind_nonneg _
  unfold scoreRow
  linarith only [all,global_nonnegative L,mul_nonneg (Int.natCast_nonneg d) pos]

#print axioms CubeSquare.Sharp.strip_eq
#print axioms CubeSquare.Sharp.global_nonnegative
#print axioms CubeSquare.Sharp.score_bound
end
end CubeSquare.Sharp
