import CubeSquare.Covers

/-! Colours seen by changing exactly one bit. Averaging over the three
target colours avoids any assumption that the colour classes have equal size. -/
namespace CubeSquare.Coupon
open Finset
open scoped Classical
noncomputable section
variable {I J A : Type} {d : ℕ}

def tog (x : I → Bool) (i : I) : I → Bool := fun k => if k=i then !(x k) else x k

@[simp] theorem tog_here (x : I → Bool) (i : I) : tog x i i = !(x i) := by simp [tog]
theorem tog_else (x : I → Bool) {i j : I} (ne : i ≠ j) : tog x j i = x i := by
  simp [tog,ne]

def Full (f : (I → Bool) → A) := ∀ x a, ∃ i, f (tog x i)=a

def Rich (n c : ℕ) : Prop :=
  ∃ (I A : Type) (_i : Fintype I) (_a : Fintype A),
    Fintype.card I = n ∧ Fintype.card A = c ∧ ∃ f : (I → Bool) → A, Full f

variable (e : Label × I ↪ Fin d) (f : (I → Bool) → A)

def sample (a : Label) (x : Vertex d) (i : I) := x (e (a,i))
def value (a : Label) (x : Vertex d) := f (sample e a x)
def token (z : A × A × A) (a : Label) : A :=
  if a=0 then z.1 else if a=1 then z.2.1 else z.2.2

theorem sample_turn (a : Label) (x : Vertex d) (i : I) :
    sample e a (turn x (e (a,i))) = tog (sample e a x) i := by
  funext k
  by_cases h : k=i
  · subst k; simp [sample]
  have ne : e (a,k) ≠ e (a,i) := fun eq => h (congrArg Prod.snd (e.injective eq))
  rw [tog_else _ h]
  exact turn_other x ne

variable [Fintype I]
def dirs (a : Label) : Finset (Fin d) := univ.image fun i => e (a,i)

theorem dirs_card (a : Label) : (dirs e a).card = Fintype.card I := by
  have h : Function.Injective (fun i => e (a,i)) := fun _ _ eq => congrArg Prod.snd (e.injective eq)
  rw [dirs,card_image_of_injective _ h,card_univ]

def frame (full : Full f) (z : A × A × A) : Frame d where
  block := dirs e
  disjoint := by
    intro a b j ma mb
    obtain ⟨i,_,rfl⟩ := mem_image.mp ma
    obtain ⟨k,_,eq⟩ := mem_image.mp mb
    exact (congrArg Prod.fst (e.injective eq)).symm
  mark a x := value e f a x = token z a
  stable := by
    intro a j out x
    have eq : sample e a (turn x j) = sample e a x := by
      funext i
      have ne : e (a,i) ≠ j := fun h => out (mem_image.mpr ⟨i,mem_univ _,h⟩)
      exact turn_other x ne
    simp only [value,eq]
  cover := by
    intro a x _
    obtain ⟨i,hi⟩ := full (sample e a x) (token z a)
    refine ⟨e (a,i),mem_image.mpr ⟨i,mem_univ _,rfl⟩,?_⟩
    rw [value,sample_turn,hi]

variable [Fintype A]

theorem single_sum (u : Label → A) (a : Label) :
    ∑ z : A × A × A, hit (u a = token z a) = (Fintype.card A)^2 := by
  have choices : a=0 ∨ a=1 ∨ a=2 := by fin_cases a <;> decide
  simp only [Fintype.sum_prod_type]
  rcases choices with rfl|rfl|rfl <;> simp [token,hit,pow_two]

theorem conjunction (p q : Prop) : hit (p ∧ q) = hit p * hit q := by
  by_cases h : p <;> simp [h,hit]

theorem across_all (x : A) : (∑ a : A, hit (x=a)) = 1 := by simp [hit]

theorem double_sum (u : Label → A) (a b : Label) (ne : a ≠ b) :
    ∑ z : A × A × A, hit (u a = token z a ∧ u b = token z b) = Fintype.card A := by
  have cases : ∀ a : Label, a=0 ∨ a=1 ∨ a=2 := by decide
  simp only [Fintype.sum_prod_type,conjunction]
  rcases cases a with rfl|rfl|rfl <;> rcases cases b with rfl|rfl|rfl <;>
    first | exact (ne rfl).elim | simp [token,←sum_mul,←mul_sum,across_all]

theorem average (full : Full f) :
    ∑ z, (frame e f full z).weight =
      (30*d*Fintype.card A+(6*d+6)*(Fintype.card A)^2)*2^d := by
  have C (a : Label) : ∑ z, (frame e f full z).centers a = (Fintype.card A)^2*2^d := by
    unfold Frame.centers
    rw [sum_comm]
    calc
      _ = ∑ _x : Vertex d, (Fintype.card A)^2 :=
        sum_congr rfl fun x _ => single_sum (fun i => value e f i x) a
      _ = _ := by simp [mul_comm]
  have P (a b : Label) (ne : a≠b) :
      ∑ z, (frame e f full z).pairs a b = Fintype.card A*2^d := by
    unfold Frame.pairs
    rw [sum_comm]
    calc
      _ = ∑ _x : Vertex d, Fintype.card A :=
        sum_congr rfl fun x _ => double_sum (fun i => value e f i x) a b ne
      _ = _ := by simp [mul_comm]
  unfold Frame.weight
  simp only [sum_add_distrib,←mul_sum,C,P 0 1 (by decide),P 0 2 (by decide),P 1 2 (by decide)]
  ring

#print axioms CubeSquare.Coupon.single_sum
#print axioms CubeSquare.Coupon.double_sum
#print axioms CubeSquare.Coupon.average
end
end CubeSquare.Coupon
