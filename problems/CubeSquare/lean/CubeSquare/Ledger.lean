import CubeSquare.Repairs

/-! A directed charge at an endpoint, and the four-term edge budget. -/
namespace CubeSquare.Frame
open SimpleGraph Finset
open scoped Classical
noncomputable section
variable {d : ℕ} {B : Frame d} {i j : Fin d} {a b : Label} {x : Vertex d}

def overlaps (B : Frame d) := ∑ x, hit (B.Multi x)

theorem overlap_bound (B : Frame d) :
    B.overlaps ≤ B.pairs 0 1 + B.pairs 0 2 + B.pairs 1 2 := by
  unfold overlaps pairs
  rw [←sum_add_distrib,←sum_add_distrib]
  refine sum_le_sum fun x _ => hit_sum ?_
  rintro ⟨a,b,ne,p,q⟩
  have cases : (B.mark 0 x ∧ B.mark 1 x) ∨ (B.mark 0 x ∧ B.mark 2 x) ∨
      (B.mark 1 x ∧ B.mark 2 x) := by
    fin_cases a <;> fin_cases b <;> simp_all [Label]
  rcases cases with h|h|h <;> rw [hit_of h] <;> omega

def toll (B : Frame d) (x : Vertex d) (j : Fin d) : ℕ :=
  hit (B.Multi x) + ∑ a, hit (j ∈ B.block a ∧ B.mark a x)

theorem no_toll (e : B.toll x j = 0) :
    ¬B.Multi x ∧ ∀ a, B.mark a x → j ∉ B.block a := by
  rw [toll,Nat.add_eq_zero_iff] at e
  constructor
  · intro h
    have := e.1
    rw [hit_of h] at this
    contradiction
  · intro a p ha
    have h := single_le_sum (f:=fun b => hit (j ∈ B.block b ∧ B.mark b x))
      (fun _ _ => Nat.zero_le _) (mem_univ a)
    rw [e.2,hit_of (show j ∈ B.block a ∧ B.mark a x from ⟨ha,p⟩)] at h
    contradiction

theorem toll_count (B : Frame d) :
    ∑ x, ∑ j, B.toll x j = d * B.overlaps + ∑ a, (B.block a).card * B.centers a := by
  have aux (a : Label) (x : Vertex d) :
      ∑ j : Fin d, hit (j ∈ B.block a ∧ B.mark a x) = (B.block a).card * hit (B.mark a x) := by
    by_cases p : B.mark a x
    · simp [p,hit]
    · simp [p,hit]
  have line (x : Vertex d) : ∑ j, B.toll x j =
      d * hit (B.Multi x) + ∑ a, (B.block a).card * hit (B.mark a x) := by
    unfold toll
    rw [sum_add_distrib,sum_const,smul_eq_mul,card_univ,Fintype.card_fin,sum_comm]
    simp_rw [aux]
  simp_rw [line]
  rw [sum_add_distrib,←mul_sum,sum_comm]
  simp_rw [←mul_sum]
  rfl

theorem reverse_count (f : Vertex d → Fin d → ℕ) :
    ∑ x, ∑ j, f (turn x j) j = ∑ x, ∑ j, f x j := by
  rw [sum_comm,sum_comm (f:=f)]
  exact sum_congr rfl fun j _ => sum_turn j (fun x => f x j)

namespace Painting
variable (T : B.Painting) {F : SimpleGraph (Vertex d)}

theorem classify (ext : T.seed ≤ F) (sat : Saturated F) (x : Vertex d) (j : Fin d) :
    hit (Uses F x j) ≤ B.toll x j + B.toll (turn x j) j +
      ∑ a, (hit (T.Active a x j) + hit (T.Extra F a x j)) := by
  apply hit_sum
  intro e
  by_cases h : B.toll x j = 0
  case neg => omega
  by_cases k : B.toll (turn x j) j = 0
  case neg => omega
  have hx := no_toll h
  have hy := no_toll k
  obtain ⟨a,p⟩ : ∃ a, B.mark a x := by
    by_contra! plain
    refine T.plain_missing ext sat plain ?_ e
    intro a q
    exact plain a ((B.stable (hy.2 a q) x).mp q)
  have out := hx.2 a p
  have q := (B.stable out x).mpr p
  have sub := single_le_sum (f:=fun b => hit (T.Active b x j) + hit (T.Extra F b x j))
      (fun _ _ => Nat.zero_le _) (mem_univ a)
  by_cases on : phase x j = T.tune j a
  · have act : T.Active a x j := ⟨out,p,on⟩
    rw [hit_of act] at sub
    omega
  · have add : T.Extra F a x j :=
      ⟨e,out,B.single_of p hx.1,B.single_of q hy.1,on⟩
    rw [hit_of add] at sub
    omega

theorem layer_budget {K : Label → ℕ}
    (extra : ∀ a, ∑ x, ∑ j, hit (T.Extra F a x j) ≤ K a)
    (large : ∀ a, 2 ≤ (B.extDirs a).card) :
    2 * (∑ x, ∑ j, ∑ a, (hit (T.Active a x j) + hit (T.Extra F a x j))) ≤
      ∑ a, ((B.extDirs a).card * B.centers a + 2*K a) := by
  have sw (x : Vertex d) :
      (∑ j, ∑ a, (hit (T.Active a x j) + hit (T.Extra F a x j))) =
      ∑ a, ∑ j, (hit (T.Active a x j) + hit (T.Extra F a x j)) := sum_comm
  simp_rw [sw]
  rw [sum_comm, mul_sum]
  refine sum_le_sum fun a _ => ?_
  simp_rw [sum_add_distrib]
  have h := T.active_count (large a)
  have e := extra a
  omega

theorem raw_budget (ext : T.seed ≤ F) (sat : Saturated F) {K : Label → ℕ}
    (extra : ∀ a, ∑ x, ∑ j, hit (T.Extra F a x j) ≤ K a)
    (large : ∀ a, 2 ≤ (B.extDirs a).card) :
    4 * Nat.card F.edgeSet ≤ 4 * d * B.overlaps +
      ∑ a, ((4 * (B.block a).card + (B.extDirs a).card) * B.centers a + 2*K a) := by
  have bound := sum_le_sum (s:=univ) fun x _ => sum_le_sum (s:=univ) fun j _ =>
    T.classify ext sat x j
  rw [total_edges sat.1] at bound
  simp_rw [sum_add_distrib] at bound
  rw [reverse_count B.toll,B.toll_count] at bound
  have other := T.layer_budget extra large
  simp_rw [sum_add_distrib] at other
  have eq (a : Label) : (4 * (B.block a).card + (B.extDirs a).card) * B.centers a + 2*K a =
      4 * ((B.block a).card * B.centers a) + ((B.extDirs a).card * B.centers a + 2*K a) := by ring
  simp_rw [eq]
  rw [sum_add_distrib,←mul_sum,sum_add_distrib]
  nlinarith only [bound,other]

theorem budget (perf : B.Perfect) (ext : T.seed ≤ F) (sat : Saturated F)
    (large : ∀ a, 2 ≤ (B.extDirs a).card) :
    4 * Nat.card F.edgeSet ≤ 4 * d * B.overlaps +
      ∑ a, (4 * (B.block a).card + (B.extDirs a).card + 6) * B.centers a := by
  apply (T.raw_budget ext sat (T.extras_count perf ext sat) large).trans
  apply Nat.add_le_add_left
  refine sum_le_sum fun a _ => ?_
  exact le_of_eq (by ring)

#print axioms CubeSquare.Frame.Painting.raw_budget
#print axioms CubeSquare.Frame.overlap_bound
#print axioms CubeSquare.Frame.Painting.classify
#print axioms CubeSquare.Frame.Painting.budget
end Painting
end
end CubeSquare.Frame
