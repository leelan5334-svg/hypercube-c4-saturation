import Mathlib.InformationTheory.Hamming
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Analysis.SpecificLimits.Basic

/-! Only host edges may be restored. The limit and construction objectives
are definitions, not proved statements. -/
namespace CubeSquare
open SimpleGraph Filter
abbrev Vertex (d : ℕ) := Fin d → Bool

def host (d : ℕ) : SimpleGraph (Vertex d) where
  Adj x y := hammingDist x y = 1
  symm := by
    constructor
    intro x y h
    exact (hammingDist_comm y x).trans h
  loopless := by constructor; intro x; simp

variable {d : ℕ}
def Free (G : SimpleGraph (Vertex d)) : Prop :=
  ∀ ⦃x a b y⦄, x ≠ b → a ≠ y → G.Adj x a → G.Adj a b →
    G.Adj b y → G.Adj y x → False

def Saturated (G : SimpleGraph (Vertex d)) : Prop :=
  G ≤ host d ∧ Free G ∧ ∀ H : SimpleGraph (Vertex d), G < H → H ≤ host d → ¬ Free H

def Realizes (d m : ℕ) : Prop :=
  ∃ G : SimpleGraph (Vertex d), Saturated G ∧ Nat.card G.edgeSet = m

def MinimumAt (d m : ℕ) : Prop :=
  Realizes d m ∧ ∀ k, Realizes d k → m ≤ k

def LimitTarget : Prop :=
  ∃ s : ℕ → ℕ, (∀ d, MinimumAt d (s d)) ∧
    ∃ c : ℝ, Tendsto (fun d : ℕ => (s d : ℝ) / 2^d) atTop (nhds c)

def ConstructionTarget : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∃ D : ℕ, ∀ d ≥ D, ∃ m : ℕ,
    Realizes d m ∧ (m : ℝ) ≤ (6-ε)*2^d

theorem saturated_of_paths (G : SimpleGraph (Vertex d)) (sub : G ≤ host d)
    (free : Free G) (paths : ∀ x y, (host d).Adj x y → ¬ G.Adj x y →
      ∃ a b, G.Adj x a ∧ G.Adj a b ∧ G.Adj b y) : Saturated G := by
  refine ⟨sub,free,?_⟩
  intro H ltH hH hf
  apply ltH.not_ge
  rw [le_iff_adj]
  intro x y hxy
  by_contra hn
  obtain ⟨a,b,hxa,hab,hby⟩ := paths x y (hH hxy) hn
  have hxb : x ≠ b := by rintro rfl; exact hn hby
  have hay : a ≠ y := by rintro rfl; exact hn hxa
  exact hf hxb hay (ltH.le hxa) (ltH.le hab) (ltH.le hby) hxy.symm

#print axioms saturated_of_paths
end CubeSquare
