import CubeSquare.Matrix

/-! One vector on each projective line. Splitting at the leading coordinate
avoids using a projectivization quotient. -/
namespace CubeSquare.Coupon
open Finset
open scoped Classical
noncomputable section

variable (K : Type) [Field K] [Fintype K]

def Lines (K : Type) [Field K] [Fintype K] (r : ℕ) : Prop :=
  ∃ (J : Type) (_ : Fintype J) (v : J → Fin r → K),
    (Fintype.card K - 1)*Fintype.card J + 1 = Fintype.card K ^ r ∧
    ∀ w : Fin r → K, ∃ (j : J) (a : K), a • v j = w

theorem first_lines : Lines K 1 := by
  refine ⟨Unit,inferInstance,fun _ _ => 1,?_,?_⟩
  · have pos := Fintype.card_pos (α:=K)
    simp only [Fintype.card_unit,mul_one,pow_one]
    omega
  intro w
  refine ⟨(),w 0,?_⟩
  funext i
  have eq : i = 0 := Subsingleton.elim _ _
  simp [eq]

theorem next_lines {r : ℕ} (base : Lines K r) : Lines K (r+1) := by
  obtain ⟨J,finite,v,sz,reach⟩ := base
  let f : (Fin r → K) ⊕ J → Fin (r+1) → K := Sum.elim
    (fun y => Fin.cons 1 y) (fun j => Fin.cons 0 (v j))
  refine ⟨(Fin r → K) ⊕ J,inferInstance,f,?_,?_⟩
  · rw [Fintype.card_sum,Fintype.card_fun,Fintype.card_fin,pow_succ]
    have low := Nat.sub_add_cancel (show 1 ≤ Fintype.card K from Fintype.card_pos)
    nlinarith only [sz,congrArg (fun n => n*Fintype.card K^r) low]
  intro w
  by_cases h : w 0=0
  · obtain ⟨j,a,eq⟩ := reach (fun i => w i.succ)
    refine ⟨.inr j,a,?_⟩
    funext i
    cases i using Fin.cases with
    | zero => simp [f,h]
    | succ i => simpa [f] using congrFun eq i
  refine ⟨.inl (fun i => (w 0)⁻¹ * w i.succ),w 0,?_⟩
  funext i
  cases i using Fin.cases with
  | zero => simp [f]
  | succ i => simp [f,h]

theorem lines {r : ℕ} (hr : 1 ≤ r) : Lines K r := by
  induction r,hr using Nat.le_induction with
  | base => exact first_lines K
  | succ _ _ ih => exact next_lines K ih

variable {K} {r k : ℕ} {J : Type} [Fintype J]

def encode (v : J → Fin r → K) (g : (Binary.Word k → Bool) → K)
    (x : J × Binary.Word k → Bool) : Fin r → K :=
  ∑ j, (g (row x j)) • (v j)

omit [Fintype K] in
theorem encode_full (v : J → Fin r → K) (reach : ∀ w : Fin r → K, ∃ j a, (a:K) • v j=w)
    (g : (Binary.Word k → Bool) → K) (full : Full g) : Full (encode v g) := by
  intro x y
  obtain ⟨j,a,eq⟩ := reach (y - encode v g x)
  obtain ⟨i,hi⟩ := full (row x j) (g (row x j)+a)
  let z := tog x (j,i)
  let piece (u : J × Binary.Word k → Bool) (l : J) : Fin r → K := g (row u l) • v l
  have rest : ∑ l ∈ univ.erase j, piece z l = ∑ l ∈ univ.erase j, piece x l := by
    refine sum_congr rfl fun l hl => ?_
    simp only [piece,z,row_else x i (mem_erase.mp hl).1]
  have main : piece z j = piece x j + a • v j := by
    simp only [piece,z,row_here,hi,add_smul]
  have change : encode v g z = encode v g x + a • v j := by
    change (∑ l, piece z l) = (∑ l, piece x l) + a • v j
    rw [←sum_erase_add univ (piece z) (mem_univ j),←sum_erase_add univ (piece x) (mem_univ j),
       rest,main,add_assoc]
  exact ⟨(j,i),by rw [show tog x (j,i) = z from rfl,change,eq,add_sub_cancel]⟩

theorem binary_alphabet (small : Fintype.card K ≤ 2^k) :
    ∃ g : (Binary.Word k → Bool) → K, Full g := by
  rw [←word_card k] at small
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le small
  refine ⟨fun x => Function.invFun e (binarySum id x),?_⟩
  intro x a
  obtain ⟨i,h⟩ := binary_full k x (e a)
  exact ⟨i,(congrArg (Function.invFun e) h).trans (Function.leftInverse_invFun e.injective a)⟩

theorem concatenate (small : Fintype.card K ≤ 2^k) (hr : 1≤r) :
    ∃ L : ℕ, (Fintype.card K-1)*L + 1= Fintype.card K ^ r ∧ Rich (L*2^k) (Fintype.card K^r) := by
  obtain ⟨J,finite,v,sz,reach⟩ := lines K hr
  obtain ⟨g,hg⟩ := binary_alphabet small
  exact ⟨Fintype.card J,sz,J × Binary.Word k,Fin r → K,inferInstance,inferInstance,
    by rw [Fintype.card_prod,word_card],by rw [Fintype.card_fun,Fintype.card_fin],
    encode v g,encode_full v reach g hg⟩

#print axioms CubeSquare.Coupon.lines
#print axioms CubeSquare.Coupon.encode_full
#print axioms CubeSquare.Coupon.concatenate
end
end CubeSquare.Coupon
