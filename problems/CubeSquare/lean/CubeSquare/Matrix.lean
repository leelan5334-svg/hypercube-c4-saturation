import CubeSquare.Coupon

/-! A binary matrix lift. A change of one entry toggles exactly one row
parity and contributes exactly one column label to the second coordinate. -/
namespace CubeSquare.Coupon
open Finset Binary
open scoped Classical
noncomputable section
variable {I J A : Type} [Fintype I] [Fintype J] {k n c : ℕ}

def binarySum (w : I → Word k) (x : I → Bool) : Word k :=
  ∑ i, if x i then w i else 0

theorem binary_change (w : I → Word k) (x : I → Bool) (i : I) :
    binarySum w (tog x i) = binarySum w x + w i := by
  let t (y : I → Bool) (j : I) := if y j then w j else 0
  have rest : ∑ j ∈ univ.erase i, t (tog x i) j = ∑ j ∈ univ.erase i, t x j := by
    refine sum_congr rfl fun j hj => ?_
    simp only [t,tog_else x (mem_erase.mp hj).1]
  have bit : t (tog x i) i = t x i + w i := by
    unfold t
    rw [tog_here]
    cases x i <;> simp [Binary.cancel]
  change (∑ j, t (tog x i) j) = (∑ j, t x j) + w i
  rw [←sum_erase_add univ (t (tog x i)) (mem_univ i),←sum_erase_add univ (t x) (mem_univ i),
      rest,bit,add_assoc]

theorem binary_full (k : ℕ) : Full (binarySum (id : Word k → Word k)) := by
  intro x y
  exact ⟨y - binarySum id x,by rw [binary_change,id_eq,add_sub_cancel]⟩

theorem word_card (k : ℕ) : Fintype.card (Word k) = 2^k := by
  simp [Word,ZMod.card]

def parity (x : J → Bool) : Bool := decide ((∑ j, digit (x j)) = 1)

theorem parity_tog (x : J → Bool) (j : J) : parity (tog x j) = !(parity x) := by
  have rest : ∑ k ∈ univ.erase j, digit (tog x j k) = ∑ k ∈ univ.erase j, digit (x k) :=
    sum_congr rfl fun k hk => by rw [tog_else x (mem_erase.mp hk).1]
  have change : ∑ k, digit (tog x j k) = (∑ k, digit (x k))+1 := by
    rw [←sum_erase_add univ (fun k => digit (tog x j k)) (mem_univ j),
        ←sum_erase_add univ (fun k => digit (x k)) (mem_univ j),rest,tog_here,add_assoc]
    rw [show ∀ b, digit (!b) = digit b + 1 by decide]
  rw [parity,parity,change]
  exact (show ∀ v : ZMod 2, decide (v+1=1) = !decide (v=1) by decide) _

def row (x : I × J → Bool) (i : I) : J → Bool := fun j => x (i,j)

omit [Fintype I] [Fintype J] in
theorem row_here (x : I × J → Bool) (i : I) (j : J) :
    row (tog x (i,j)) i = tog (row x i) j := by
  funext l
  by_cases e : l=j
  · subst l; simp [row]
  have ne : (i,l) ≠ (i,j) := fun h => e (congrArg Prod.snd h)
  rw [tog_else _ e]
  exact tog_else x ne

omit [Fintype I] [Fintype J] in
theorem row_else (x : I × J → Bool) {i l : I} (j : J) (h : l ≠ i) :
    row (tog x (i,j)) l = row x l := by
  funext k
  exact tog_else x (show (l,k) ≠ (i,j) from fun e => h (congrArg Prod.fst e))

def byRow (x : I × J → Bool) : I → Bool := fun i => parity (row x i)

omit [Fintype I] in
theorem toggle_row (x : I × J → Bool) (i : I) (j : J) :
    byRow (tog x (i,j)) = tog (byRow x) i := by
  funext l
  by_cases h : l=i
  · subst l
    rw [tog_here,byRow,row_here,parity_tog]
    rfl
  rw [tog_else _ h,byRow,row_else x j h]
  rfl

def amplify (f : (I → Bool) → A) (k : ℕ) (x : I × Word k → Bool) : A × Word k :=
  (f (byRow x),binarySum Prod.snd x)

theorem amplify_full {f : (I → Bool) → A} (h : Full f) (k : ℕ) :
    Full (amplify f k) := by
  rintro x ⟨a,b⟩
  obtain ⟨i,hi⟩ := h (byRow x) a
  let j := b - binarySum Prod.snd x
  refine ⟨(i,j),?_⟩
  simp only [amplify,toggle_row,hi,binary_change,j,add_sub_cancel]

theorem rich_scale (h : Rich n c) (k : ℕ) : Rich (n*2^k) (c*2^k) := by
  obtain ⟨D,B,di,da,rfl,rfl,f,full⟩ := h
  exact ⟨D × Word k,B × Word k,inferInstance,inferInstance,
    by rw [Fintype.card_prod,word_card],by rw [Fintype.card_prod,word_card],
    amplify f k,amplify_full full k⟩

#print axioms CubeSquare.Coupon.binary_full
#print axioms CubeSquare.Coupon.amplify_full
#print axioms CubeSquare.Coupon.rich_scale
end
end CubeSquare.Coupon
