import CubeIncidence.Rank

/-! All permitted first faces, after the proved symmetry reductions. -/
namespace CubeSquare.Incidence
open Tone
noncomputable section
set_option maxHeartbeats 16000000
set_option maxRecDepth 16384

/- For the larger batches we fix the colours on the second plate
before computing the Boolean expression. Each such leaf is checked
separately, so an independent kernel need not retain a cache for
all opposite faces at once. -/
def atTopColours (P : Plate) (i j k l : Tone) :=
  !(legal P && first (rank P) P) ||
  allB fun u => allB fun v => allB fun w => allB fun z =>
    let T : Plate := ⟨i,j,k,l,u,v,w,z⟩
    !legal T || (!first (rank P) T || allLinks fun X =>
      !(matchesAt P T X && rim (rank P) P T X) || decide (216000000000 ≤ total P T X))

def twoPlates (a b c d i j k l : Tone) : Bool :=
  allB fun u => allB fun v => allB fun w => allB fun z =>
    atTopColours ⟨a,b,c,d,u,v,w,z⟩ i j k l

theorem join_colours (a b c d : Tone) (h : ∀ i j k l, twoPlates a b c d i j k l) :
    batch a b c d := by
  unfold batch
  unfold twoPlates at h
  apply allB_of
  intro u
  apply allB_of
  intro v
  apply allB_of
  intro w
  apply allB_of
  intro z
  let P : Plate := ⟨a,b,c,d,u,v,w,z⟩
  change test P = true
  unfold test
  cases e : legal P && first (rank P) P
  · rfl
  · simp only [Bool.not_true,Bool.false_or]
    unfold allPlates
    apply allT_of
    intro i
    apply allT_of
    intro j
    apply allT_of
    intro k
    apply allT_of
    intro l
    have step : atTopColours P i j k l :=
      getB (getB (getB (getB (h i j k l) u) v) w) z
    simp only [atTopColours,e,Bool.not_true,Bool.false_or] at step
    exact step

theorem batch0 : batch grey grey grey grey = true := by decide +kernel
theorem batch1 : batch grey grey grey red = true := by decide +kernel
theorem batch2 : batch grey grey grey blue = true := by decide +kernel
theorem batch3 : batch grey grey red grey = true := by decide +kernel
theorem batch4 : batch grey grey red red = true := by decide +kernel
theorem batch5 : batch grey grey red blue = true := by decide +kernel
theorem batch6 : batch grey grey blue grey = true := by decide +kernel
theorem batch7 : batch grey grey blue red = true := by decide +kernel
theorem eval_8_0 : (allT fun k => allT fun l => twoPlates grey grey blue blue grey grey k l) = true := by decide +kernel
theorem eval_8_1 : (allT fun k => allT fun l => twoPlates grey grey blue blue grey red k l) = true := by decide +kernel
theorem eval_8_2 : (allT fun k => allT fun l => twoPlates grey grey blue blue grey blue k l) = true := by decide +kernel
theorem eval_8_3 : (allT fun k => allT fun l => twoPlates grey grey blue blue red grey k l) = true := by decide +kernel
theorem eval_8_4 : (allT fun k => allT fun l => twoPlates grey grey blue blue red red k l) = true := by decide +kernel
theorem eval_8_5 : (allT fun k => allT fun l => twoPlates grey grey blue blue red blue k l) = true := by decide +kernel
theorem eval_8_6 : (allT fun k => allT fun l => twoPlates grey grey blue blue blue grey k l) = true := by decide +kernel
theorem eval_8_7 : (allT fun k => allT fun l => twoPlates grey grey blue blue blue red k l) = true := by decide +kernel
theorem eval_8_8 : (allT fun k => allT fun l => twoPlates grey grey blue blue blue blue k l) = true := by decide +kernel

theorem batch8 : batch grey grey blue blue = true := by
  apply join_colours
  intro i j k l
  cases i <;> cases j
  · exact getT (getT eval_8_0 k) l
  · exact getT (getT eval_8_1 k) l
  · exact getT (getT eval_8_2 k) l
  · exact getT (getT eval_8_3 k) l
  · exact getT (getT eval_8_4 k) l
  · exact getT (getT eval_8_5 k) l
  · exact getT (getT eval_8_6 k) l
  · exact getT (getT eval_8_7 k) l
  · exact getT (getT eval_8_8 k) l

theorem batch9 : batch grey red grey grey = true := by decide +kernel
theorem batch10 : batch grey red grey red = true := by decide +kernel
theorem batch11 : batch grey red grey blue = true := by decide +kernel
theorem batch12 : batch grey red red grey = true := by decide +kernel
theorem batch13 : batch grey red red red = true := by decide +kernel
theorem batch14 : batch grey red red blue = true := by decide +kernel
theorem batch15 : batch grey red blue grey = true := by decide +kernel
theorem batch16 : batch grey red blue red = true := by decide +kernel
theorem eval_17_0 : (allT fun k => allT fun l => twoPlates grey red blue blue grey grey k l) = true := by decide +kernel
theorem eval_17_1 : (allT fun k => allT fun l => twoPlates grey red blue blue grey red k l) = true := by decide +kernel
theorem eval_17_2 : (allT fun k => allT fun l => twoPlates grey red blue blue grey blue k l) = true := by decide +kernel
theorem eval_17_3 : (allT fun k => allT fun l => twoPlates grey red blue blue red grey k l) = true := by decide +kernel
theorem eval_17_4 : (allT fun k => allT fun l => twoPlates grey red blue blue red red k l) = true := by decide +kernel
theorem eval_17_5 : (allT fun k => allT fun l => twoPlates grey red blue blue red blue k l) = true := by decide +kernel
theorem eval_17_6 : (allT fun k => allT fun l => twoPlates grey red blue blue blue grey k l) = true := by decide +kernel
theorem eval_17_7 : (allT fun k => allT fun l => twoPlates grey red blue blue blue red k l) = true := by decide +kernel
theorem eval_17_8 : (allT fun k => allT fun l => twoPlates grey red blue blue blue blue k l) = true := by decide +kernel

theorem batch17 : batch grey red blue blue = true := by
  apply join_colours
  intro i j k l
  cases i <;> cases j
  · exact getT (getT eval_17_0 k) l
  · exact getT (getT eval_17_1 k) l
  · exact getT (getT eval_17_2 k) l
  · exact getT (getT eval_17_3 k) l
  · exact getT (getT eval_17_4 k) l
  · exact getT (getT eval_17_5 k) l
  · exact getT (getT eval_17_6 k) l
  · exact getT (getT eval_17_7 k) l
  · exact getT (getT eval_17_8 k) l

theorem batch18 : batch grey blue grey grey = true := by decide +kernel
theorem batch19 : batch grey blue grey red = true := by decide +kernel
theorem batch20 : batch grey blue grey blue = true := by decide +kernel
theorem batch21 : batch grey blue red grey = true := by decide +kernel
theorem batch22 : batch grey blue red red = true := by decide +kernel
theorem eval_23_0 : (allT fun k => allT fun l => twoPlates grey blue red blue grey grey k l) = true := by decide +kernel
theorem eval_23_1 : (allT fun k => allT fun l => twoPlates grey blue red blue grey red k l) = true := by decide +kernel
theorem eval_23_2 : (allT fun k => allT fun l => twoPlates grey blue red blue grey blue k l) = true := by decide +kernel
theorem eval_23_3 : (allT fun k => allT fun l => twoPlates grey blue red blue red grey k l) = true := by decide +kernel
theorem eval_23_4 : (allT fun k => allT fun l => twoPlates grey blue red blue red red k l) = true := by decide +kernel
theorem eval_23_5 : (allT fun k => allT fun l => twoPlates grey blue red blue red blue k l) = true := by decide +kernel
theorem eval_23_6 : (allT fun k => allT fun l => twoPlates grey blue red blue blue grey k l) = true := by decide +kernel
theorem eval_23_7 : (allT fun k => allT fun l => twoPlates grey blue red blue blue red k l) = true := by decide +kernel
theorem eval_23_8 : (allT fun k => allT fun l => twoPlates grey blue red blue blue blue k l) = true := by decide +kernel

theorem batch23 : batch grey blue red blue = true := by
  apply join_colours
  intro i j k l
  cases i <;> cases j
  · exact getT (getT eval_23_0 k) l
  · exact getT (getT eval_23_1 k) l
  · exact getT (getT eval_23_2 k) l
  · exact getT (getT eval_23_3 k) l
  · exact getT (getT eval_23_4 k) l
  · exact getT (getT eval_23_5 k) l
  · exact getT (getT eval_23_6 k) l
  · exact getT (getT eval_23_7 k) l
  · exact getT (getT eval_23_8 k) l

theorem batch24 : batch grey blue blue grey = true := by decide +kernel
theorem batch25 : batch grey blue blue red = true := by decide +kernel
theorem eval_26_0 : (allT fun k => allT fun l => twoPlates grey blue blue blue grey grey k l) = true := by decide +kernel
theorem eval_26_1 : (allT fun k => allT fun l => twoPlates grey blue blue blue grey red k l) = true := by decide +kernel
theorem eval_26_2 : (allT fun k => allT fun l => twoPlates grey blue blue blue grey blue k l) = true := by decide +kernel
theorem eval_26_3 : (allT fun k => allT fun l => twoPlates grey blue blue blue red grey k l) = true := by decide +kernel
theorem eval_26_4 : (allT fun k => allT fun l => twoPlates grey blue blue blue red red k l) = true := by decide +kernel
theorem eval_26_5 : (allT fun k => allT fun l => twoPlates grey blue blue blue red blue k l) = true := by decide +kernel
theorem eval_26_6 : (allT fun k => allT fun l => twoPlates grey blue blue blue blue grey k l) = true := by decide +kernel
theorem eval_26_7 : (allT fun k => allT fun l => twoPlates grey blue blue blue blue red k l) = true := by decide +kernel
theorem eval_26_8 : (allT fun k => allT fun l => twoPlates grey blue blue blue blue blue k l) = true := by decide +kernel

theorem batch26 : batch grey blue blue blue = true := by
  apply join_colours
  intro i j k l
  cases i <;> cases j
  · exact getT (getT eval_26_0 k) l
  · exact getT (getT eval_26_1 k) l
  · exact getT (getT eval_26_2 k) l
  · exact getT (getT eval_26_3 k) l
  · exact getT (getT eval_26_4 k) l
  · exact getT (getT eval_26_5 k) l
  · exact getT (getT eval_26_6 k) l
  · exact getT (getT eval_26_7 k) l
  · exact getT (getT eval_26_8 k) l

theorem batch27 : batch red grey grey grey = true := by decide +kernel
theorem eval_28_0 : (allT fun k => allT fun l => twoPlates red grey grey red grey grey k l) = true := by decide +kernel
theorem eval_28_1 : (allT fun k => allT fun l => twoPlates red grey grey red grey red k l) = true := by decide +kernel
theorem eval_28_2 : (allT fun k => allT fun l => twoPlates red grey grey red grey blue k l) = true := by decide +kernel
theorem eval_28_3 : (allT fun k => allT fun l => twoPlates red grey grey red red grey k l) = true := by decide +kernel
theorem eval_28_4 : (allT fun k => allT fun l => twoPlates red grey grey red red red k l) = true := by decide +kernel
theorem eval_28_5 : (allT fun k => allT fun l => twoPlates red grey grey red red blue k l) = true := by decide +kernel
theorem eval_28_6 : (allT fun k => allT fun l => twoPlates red grey grey red blue grey k l) = true := by decide +kernel
theorem eval_28_7 : (allT fun k => allT fun l => twoPlates red grey grey red blue red k l) = true := by decide +kernel
theorem eval_28_8 : (allT fun k => allT fun l => twoPlates red grey grey red blue blue k l) = true := by decide +kernel

theorem batch28 : batch red grey grey red = true := by
  apply join_colours
  intro i j k l
  cases i <;> cases j
  · exact getT (getT eval_28_0 k) l
  · exact getT (getT eval_28_1 k) l
  · exact getT (getT eval_28_2 k) l
  · exact getT (getT eval_28_3 k) l
  · exact getT (getT eval_28_4 k) l
  · exact getT (getT eval_28_5 k) l
  · exact getT (getT eval_28_6 k) l
  · exact getT (getT eval_28_7 k) l
  · exact getT (getT eval_28_8 k) l

theorem eval_29_0 : (allT fun k => allT fun l => twoPlates red grey grey blue grey grey k l) = true := by decide +kernel
theorem eval_29_1 : (allT fun k => allT fun l => twoPlates red grey grey blue grey red k l) = true := by decide +kernel
theorem eval_29_2 : (allT fun k => allT fun l => twoPlates red grey grey blue grey blue k l) = true := by decide +kernel
theorem eval_29_3 : (allT fun k => allT fun l => twoPlates red grey grey blue red grey k l) = true := by decide +kernel
theorem eval_29_4 : (allT fun k => allT fun l => twoPlates red grey grey blue red red k l) = true := by decide +kernel
theorem eval_29_5 : (allT fun k => allT fun l => twoPlates red grey grey blue red blue k l) = true := by decide +kernel
theorem eval_29_6 : (allT fun k => allT fun l => twoPlates red grey grey blue blue grey k l) = true := by decide +kernel
theorem eval_29_7 : (allT fun k => allT fun l => twoPlates red grey grey blue blue red k l) = true := by decide +kernel
theorem eval_29_8 : (allT fun k => allT fun l => twoPlates red grey grey blue blue blue k l) = true := by decide +kernel

theorem batch29 : batch red grey grey blue = true := by
  apply join_colours
  intro i j k l
  cases i <;> cases j
  · exact getT (getT eval_29_0 k) l
  · exact getT (getT eval_29_1 k) l
  · exact getT (getT eval_29_2 k) l
  · exact getT (getT eval_29_3 k) l
  · exact getT (getT eval_29_4 k) l
  · exact getT (getT eval_29_5 k) l
  · exact getT (getT eval_29_6 k) l
  · exact getT (getT eval_29_7 k) l
  · exact getT (getT eval_29_8 k) l

theorem batch30 : batch red grey red grey = true := by decide +kernel
theorem eval_31_0 : (allT fun l => twoPlates red grey red red grey grey grey l) = true := by decide +kernel
theorem eval_31_1 : (allT fun l => twoPlates red grey red red grey grey red l) = true := by decide +kernel
theorem eval_31_2 : (allT fun l => twoPlates red grey red red grey grey blue l) = true := by decide +kernel
theorem eval_31_3 : (allT fun l => twoPlates red grey red red grey red grey l) = true := by decide +kernel
theorem eval_31_4 : (allT fun l => twoPlates red grey red red grey red red l) = true := by decide +kernel
theorem eval_31_5 : (allT fun l => twoPlates red grey red red grey red blue l) = true := by decide +kernel
theorem eval_31_6 : (allT fun l => twoPlates red grey red red grey blue grey l) = true := by decide +kernel
theorem eval_31_7 : (allT fun l => twoPlates red grey red red grey blue red l) = true := by decide +kernel
theorem eval_31_8 : (allT fun l => twoPlates red grey red red grey blue blue l) = true := by decide +kernel
theorem eval_31_9 : (allT fun l => twoPlates red grey red red red grey grey l) = true := by decide +kernel
theorem eval_31_10 : (allT fun l => twoPlates red grey red red red grey red l) = true := by decide +kernel
theorem eval_31_11 : (allT fun l => twoPlates red grey red red red grey blue l) = true := by decide +kernel
theorem eval_31_12 : (allT fun l => twoPlates red grey red red red red grey l) = true := by decide +kernel
theorem eval_31_13 : (allT fun l => twoPlates red grey red red red red red l) = true := by decide +kernel
theorem eval_31_14 : (allT fun l => twoPlates red grey red red red red blue l) = true := by decide +kernel
theorem eval_31_15 : (allT fun l => twoPlates red grey red red red blue grey l) = true := by decide +kernel
theorem eval_31_16 : (allT fun l => twoPlates red grey red red red blue red l) = true := by decide +kernel
theorem eval_31_17 : (allT fun l => twoPlates red grey red red red blue blue l) = true := by decide +kernel
theorem eval_31_18 : (allT fun l => twoPlates red grey red red blue grey grey l) = true := by decide +kernel
theorem eval_31_19 : (allT fun l => twoPlates red grey red red blue grey red l) = true := by decide +kernel
theorem eval_31_20 : (allT fun l => twoPlates red grey red red blue grey blue l) = true := by decide +kernel
theorem eval_31_21 : (allT fun l => twoPlates red grey red red blue red grey l) = true := by decide +kernel
theorem eval_31_22 : (allT fun l => twoPlates red grey red red blue red red l) = true := by decide +kernel
theorem eval_31_23 : (allT fun l => twoPlates red grey red red blue red blue l) = true := by decide +kernel
theorem eval_31_24 : (allT fun l => twoPlates red grey red red blue blue grey l) = true := by decide +kernel
theorem eval_31_25 : (allT fun l => twoPlates red grey red red blue blue red l) = true := by decide +kernel
theorem eval_31_26 : (allT fun l => twoPlates red grey red red blue blue blue l) = true := by decide +kernel

theorem batch31 : batch red grey red red = true := by
  apply join_colours
  intro i j k l
  cases i <;> cases j <;> cases k
  · exact getT eval_31_0 l
  · exact getT eval_31_1 l
  · exact getT eval_31_2 l
  · exact getT eval_31_3 l
  · exact getT eval_31_4 l
  · exact getT eval_31_5 l
  · exact getT eval_31_6 l
  · exact getT eval_31_7 l
  · exact getT eval_31_8 l
  · exact getT eval_31_9 l
  · exact getT eval_31_10 l
  · exact getT eval_31_11 l
  · exact getT eval_31_12 l
  · exact getT eval_31_13 l
  · exact getT eval_31_14 l
  · exact getT eval_31_15 l
  · exact getT eval_31_16 l
  · exact getT eval_31_17 l
  · exact getT eval_31_18 l
  · exact getT eval_31_19 l
  · exact getT eval_31_20 l
  · exact getT eval_31_21 l
  · exact getT eval_31_22 l
  · exact getT eval_31_23 l
  · exact getT eval_31_24 l
  · exact getT eval_31_25 l
  · exact getT eval_31_26 l

theorem eval_32_0 : (allT fun l => twoPlates red grey red blue grey grey grey l) = true := by decide +kernel
theorem eval_32_1 : (allT fun l => twoPlates red grey red blue grey grey red l) = true := by decide +kernel
theorem eval_32_2 : (allT fun l => twoPlates red grey red blue grey grey blue l) = true := by decide +kernel
theorem eval_32_3 : (allT fun l => twoPlates red grey red blue grey red grey l) = true := by decide +kernel
theorem eval_32_4 : (allT fun l => twoPlates red grey red blue grey red red l) = true := by decide +kernel
theorem eval_32_5 : (allT fun l => twoPlates red grey red blue grey red blue l) = true := by decide +kernel
theorem eval_32_6 : (allT fun l => twoPlates red grey red blue grey blue grey l) = true := by decide +kernel
theorem eval_32_7 : (allT fun l => twoPlates red grey red blue grey blue red l) = true := by decide +kernel
theorem eval_32_8 : (allT fun l => twoPlates red grey red blue grey blue blue l) = true := by decide +kernel
theorem eval_32_9 : (allT fun l => twoPlates red grey red blue red grey grey l) = true := by decide +kernel
theorem eval_32_10 : (allT fun l => twoPlates red grey red blue red grey red l) = true := by decide +kernel
theorem eval_32_11 : (allT fun l => twoPlates red grey red blue red grey blue l) = true := by decide +kernel
theorem eval_32_12 : (allT fun l => twoPlates red grey red blue red red grey l) = true := by decide +kernel
theorem eval_32_13 : (allT fun l => twoPlates red grey red blue red red red l) = true := by decide +kernel
theorem eval_32_14 : (allT fun l => twoPlates red grey red blue red red blue l) = true := by decide +kernel
theorem eval_32_15 : (allT fun l => twoPlates red grey red blue red blue grey l) = true := by decide +kernel
theorem eval_32_16 : (allT fun l => twoPlates red grey red blue red blue red l) = true := by decide +kernel
theorem eval_32_17 : (allT fun l => twoPlates red grey red blue red blue blue l) = true := by decide +kernel
theorem eval_32_18 : (allT fun l => twoPlates red grey red blue blue grey grey l) = true := by decide +kernel
theorem eval_32_19 : (allT fun l => twoPlates red grey red blue blue grey red l) = true := by decide +kernel
theorem eval_32_20 : (allT fun l => twoPlates red grey red blue blue grey blue l) = true := by decide +kernel
theorem eval_32_21 : (allT fun l => twoPlates red grey red blue blue red grey l) = true := by decide +kernel
theorem eval_32_22 : (allT fun l => twoPlates red grey red blue blue red red l) = true := by decide +kernel
theorem eval_32_23 : (allT fun l => twoPlates red grey red blue blue red blue l) = true := by decide +kernel
theorem eval_32_24 : (allT fun l => twoPlates red grey red blue blue blue grey l) = true := by decide +kernel
theorem eval_32_25 : (allT fun l => twoPlates red grey red blue blue blue red l) = true := by decide +kernel
theorem eval_32_26 : (allT fun l => twoPlates red grey red blue blue blue blue l) = true := by decide +kernel

theorem batch32 : batch red grey red blue = true := by
  apply join_colours
  intro i j k l
  cases i <;> cases j <;> cases k
  · exact getT eval_32_0 l
  · exact getT eval_32_1 l
  · exact getT eval_32_2 l
  · exact getT eval_32_3 l
  · exact getT eval_32_4 l
  · exact getT eval_32_5 l
  · exact getT eval_32_6 l
  · exact getT eval_32_7 l
  · exact getT eval_32_8 l
  · exact getT eval_32_9 l
  · exact getT eval_32_10 l
  · exact getT eval_32_11 l
  · exact getT eval_32_12 l
  · exact getT eval_32_13 l
  · exact getT eval_32_14 l
  · exact getT eval_32_15 l
  · exact getT eval_32_16 l
  · exact getT eval_32_17 l
  · exact getT eval_32_18 l
  · exact getT eval_32_19 l
  · exact getT eval_32_20 l
  · exact getT eval_32_21 l
  · exact getT eval_32_22 l
  · exact getT eval_32_23 l
  · exact getT eval_32_24 l
  · exact getT eval_32_25 l
  · exact getT eval_32_26 l

theorem batch33 : batch red grey blue grey = true := by decide +kernel
theorem eval_34_0 : (allT fun l => twoPlates red grey blue red grey grey grey l) = true := by decide +kernel
theorem eval_34_1 : (allT fun l => twoPlates red grey blue red grey grey red l) = true := by decide +kernel
theorem eval_34_2 : (allT fun l => twoPlates red grey blue red grey grey blue l) = true := by decide +kernel
theorem eval_34_3 : (allT fun l => twoPlates red grey blue red grey red grey l) = true := by decide +kernel
theorem eval_34_4 : (allT fun l => twoPlates red grey blue red grey red red l) = true := by decide +kernel
theorem eval_34_5 : (allT fun l => twoPlates red grey blue red grey red blue l) = true := by decide +kernel
theorem eval_34_6 : (allT fun l => twoPlates red grey blue red grey blue grey l) = true := by decide +kernel
theorem eval_34_7 : (allT fun l => twoPlates red grey blue red grey blue red l) = true := by decide +kernel
theorem eval_34_8 : (allT fun l => twoPlates red grey blue red grey blue blue l) = true := by decide +kernel
theorem eval_34_9 : (allT fun l => twoPlates red grey blue red red grey grey l) = true := by decide +kernel
theorem eval_34_10 : (allT fun l => twoPlates red grey blue red red grey red l) = true := by decide +kernel
theorem eval_34_11 : (allT fun l => twoPlates red grey blue red red grey blue l) = true := by decide +kernel
theorem eval_34_12 : (allT fun l => twoPlates red grey blue red red red grey l) = true := by decide +kernel
theorem eval_34_13 : (allT fun l => twoPlates red grey blue red red red red l) = true := by decide +kernel
theorem eval_34_14 : (allT fun l => twoPlates red grey blue red red red blue l) = true := by decide +kernel
theorem eval_34_15 : (allT fun l => twoPlates red grey blue red red blue grey l) = true := by decide +kernel
theorem eval_34_16 : (allT fun l => twoPlates red grey blue red red blue red l) = true := by decide +kernel
theorem eval_34_17 : (allT fun l => twoPlates red grey blue red red blue blue l) = true := by decide +kernel
theorem eval_34_18 : (allT fun l => twoPlates red grey blue red blue grey grey l) = true := by decide +kernel
theorem eval_34_19 : (allT fun l => twoPlates red grey blue red blue grey red l) = true := by decide +kernel
theorem eval_34_20 : (allT fun l => twoPlates red grey blue red blue grey blue l) = true := by decide +kernel
theorem eval_34_21 : (allT fun l => twoPlates red grey blue red blue red grey l) = true := by decide +kernel
theorem eval_34_22 : (allT fun l => twoPlates red grey blue red blue red red l) = true := by decide +kernel
theorem eval_34_23 : (allT fun l => twoPlates red grey blue red blue red blue l) = true := by decide +kernel
theorem eval_34_24 : (allT fun l => twoPlates red grey blue red blue blue grey l) = true := by decide +kernel
theorem eval_34_25 : (allT fun l => twoPlates red grey blue red blue blue red l) = true := by decide +kernel
theorem eval_34_26 : (allT fun l => twoPlates red grey blue red blue blue blue l) = true := by decide +kernel

theorem batch34 : batch red grey blue red = true := by
  apply join_colours
  intro i j k l
  cases i <;> cases j <;> cases k
  · exact getT eval_34_0 l
  · exact getT eval_34_1 l
  · exact getT eval_34_2 l
  · exact getT eval_34_3 l
  · exact getT eval_34_4 l
  · exact getT eval_34_5 l
  · exact getT eval_34_6 l
  · exact getT eval_34_7 l
  · exact getT eval_34_8 l
  · exact getT eval_34_9 l
  · exact getT eval_34_10 l
  · exact getT eval_34_11 l
  · exact getT eval_34_12 l
  · exact getT eval_34_13 l
  · exact getT eval_34_14 l
  · exact getT eval_34_15 l
  · exact getT eval_34_16 l
  · exact getT eval_34_17 l
  · exact getT eval_34_18 l
  · exact getT eval_34_19 l
  · exact getT eval_34_20 l
  · exact getT eval_34_21 l
  · exact getT eval_34_22 l
  · exact getT eval_34_23 l
  · exact getT eval_34_24 l
  · exact getT eval_34_25 l
  · exact getT eval_34_26 l

theorem eval_35_0 : (allT fun l => twoPlates red grey blue blue grey grey grey l) = true := by decide +kernel
theorem eval_35_1 : (allT fun l => twoPlates red grey blue blue grey grey red l) = true := by decide +kernel
theorem eval_35_2 : (allT fun l => twoPlates red grey blue blue grey grey blue l) = true := by decide +kernel
theorem eval_35_3 : (allT fun l => twoPlates red grey blue blue grey red grey l) = true := by decide +kernel
theorem eval_35_4 : (allT fun l => twoPlates red grey blue blue grey red red l) = true := by decide +kernel
theorem eval_35_5 : (allT fun l => twoPlates red grey blue blue grey red blue l) = true := by decide +kernel
theorem eval_35_6 : (allT fun l => twoPlates red grey blue blue grey blue grey l) = true := by decide +kernel
theorem eval_35_7 : (allT fun l => twoPlates red grey blue blue grey blue red l) = true := by decide +kernel
theorem eval_35_8 : (allT fun l => twoPlates red grey blue blue grey blue blue l) = true := by decide +kernel
theorem eval_35_9 : (allT fun l => twoPlates red grey blue blue red grey grey l) = true := by decide +kernel
theorem eval_35_10 : (allT fun l => twoPlates red grey blue blue red grey red l) = true := by decide +kernel
theorem eval_35_11 : (allT fun l => twoPlates red grey blue blue red grey blue l) = true := by decide +kernel
theorem eval_35_12 : (allT fun l => twoPlates red grey blue blue red red grey l) = true := by decide +kernel
theorem eval_35_13 : (allT fun l => twoPlates red grey blue blue red red red l) = true := by decide +kernel
theorem eval_35_14 : (allT fun l => twoPlates red grey blue blue red red blue l) = true := by decide +kernel
theorem eval_35_15 : (allT fun l => twoPlates red grey blue blue red blue grey l) = true := by decide +kernel
theorem eval_35_16 : (allT fun l => twoPlates red grey blue blue red blue red l) = true := by decide +kernel
theorem eval_35_17 : (allT fun l => twoPlates red grey blue blue red blue blue l) = true := by decide +kernel
theorem eval_35_18 : (allT fun l => twoPlates red grey blue blue blue grey grey l) = true := by decide +kernel
theorem eval_35_19 : (allT fun l => twoPlates red grey blue blue blue grey red l) = true := by decide +kernel
theorem eval_35_20 : (allT fun l => twoPlates red grey blue blue blue grey blue l) = true := by decide +kernel
theorem eval_35_21 : (allT fun l => twoPlates red grey blue blue blue red grey l) = true := by decide +kernel
theorem eval_35_22 : (allT fun l => twoPlates red grey blue blue blue red red l) = true := by decide +kernel
theorem eval_35_23 : (allT fun l => twoPlates red grey blue blue blue red blue l) = true := by decide +kernel
theorem eval_35_24 : (allT fun l => twoPlates red grey blue blue blue blue grey l) = true := by decide +kernel
theorem eval_35_25 : (allT fun l => twoPlates red grey blue blue blue blue red l) = true := by decide +kernel
theorem eval_35_26 : (allT fun l => twoPlates red grey blue blue blue blue blue l) = true := by decide +kernel

theorem batch35 : batch red grey blue blue = true := by
  apply join_colours
  intro i j k l
  cases i <;> cases j <;> cases k
  · exact getT eval_35_0 l
  · exact getT eval_35_1 l
  · exact getT eval_35_2 l
  · exact getT eval_35_3 l
  · exact getT eval_35_4 l
  · exact getT eval_35_5 l
  · exact getT eval_35_6 l
  · exact getT eval_35_7 l
  · exact getT eval_35_8 l
  · exact getT eval_35_9 l
  · exact getT eval_35_10 l
  · exact getT eval_35_11 l
  · exact getT eval_35_12 l
  · exact getT eval_35_13 l
  · exact getT eval_35_14 l
  · exact getT eval_35_15 l
  · exact getT eval_35_16 l
  · exact getT eval_35_17 l
  · exact getT eval_35_18 l
  · exact getT eval_35_19 l
  · exact getT eval_35_20 l
  · exact getT eval_35_21 l
  · exact getT eval_35_22 l
  · exact getT eval_35_23 l
  · exact getT eval_35_24 l
  · exact getT eval_35_25 l
  · exact getT eval_35_26 l

theorem batch36 : batch red red grey grey = true := by decide +kernel
theorem batch37 : batch red red grey red = true := by decide +kernel
theorem eval_38_0 : (allT fun k => allT fun l => twoPlates red red grey blue grey grey k l) = true := by decide +kernel
theorem eval_38_1 : (allT fun k => allT fun l => twoPlates red red grey blue grey red k l) = true := by decide +kernel
theorem eval_38_2 : (allT fun k => allT fun l => twoPlates red red grey blue grey blue k l) = true := by decide +kernel
theorem eval_38_3 : (allT fun k => allT fun l => twoPlates red red grey blue red grey k l) = true := by decide +kernel
theorem eval_38_4 : (allT fun k => allT fun l => twoPlates red red grey blue red red k l) = true := by decide +kernel
theorem eval_38_5 : (allT fun k => allT fun l => twoPlates red red grey blue red blue k l) = true := by decide +kernel
theorem eval_38_6 : (allT fun k => allT fun l => twoPlates red red grey blue blue grey k l) = true := by decide +kernel
theorem eval_38_7 : (allT fun k => allT fun l => twoPlates red red grey blue blue red k l) = true := by decide +kernel
theorem eval_38_8 : (allT fun k => allT fun l => twoPlates red red grey blue blue blue k l) = true := by decide +kernel

theorem batch38 : batch red red grey blue = true := by
  apply join_colours
  intro i j k l
  cases i <;> cases j
  · exact getT (getT eval_38_0 k) l
  · exact getT (getT eval_38_1 k) l
  · exact getT (getT eval_38_2 k) l
  · exact getT (getT eval_38_3 k) l
  · exact getT (getT eval_38_4 k) l
  · exact getT (getT eval_38_5 k) l
  · exact getT (getT eval_38_6 k) l
  · exact getT (getT eval_38_7 k) l
  · exact getT (getT eval_38_8 k) l

theorem batch39 : batch red red red grey = true := by decide +kernel
theorem eval_40_0 : (twoPlates red red red red grey grey grey grey) = true := by decide +kernel
theorem eval_40_1 : (twoPlates red red red red grey grey grey red) = true := by decide +kernel
theorem eval_40_2 : (twoPlates red red red red grey grey grey blue) = true := by decide +kernel
theorem eval_40_3 : (twoPlates red red red red grey grey red grey) = true := by decide +kernel
theorem eval_40_4 : (twoPlates red red red red grey grey red red) = true := by decide +kernel
theorem eval_40_5 : (twoPlates red red red red grey grey red blue) = true := by decide +kernel
theorem eval_40_6 : (twoPlates red red red red grey grey blue grey) = true := by decide +kernel
theorem eval_40_7 : (twoPlates red red red red grey grey blue red) = true := by decide +kernel
theorem eval_40_8 : (twoPlates red red red red grey grey blue blue) = true := by decide +kernel
theorem eval_40_9 : (twoPlates red red red red grey red grey grey) = true := by decide +kernel
theorem eval_40_10 : (twoPlates red red red red grey red grey red) = true := by decide +kernel
theorem eval_40_11 : (twoPlates red red red red grey red grey blue) = true := by decide +kernel
theorem eval_40_12 : (twoPlates red red red red grey red red grey) = true := by decide +kernel
theorem eval_40_13 : (twoPlates red red red red grey red red red) = true := by decide +kernel
theorem eval_40_14 : (twoPlates red red red red grey red red blue) = true := by decide +kernel
theorem eval_40_15 : (twoPlates red red red red grey red blue grey) = true := by decide +kernel
theorem eval_40_16 : (twoPlates red red red red grey red blue red) = true := by decide +kernel
theorem eval_40_17 : (twoPlates red red red red grey red blue blue) = true := by decide +kernel
theorem eval_40_18 : (twoPlates red red red red grey blue grey grey) = true := by decide +kernel
theorem eval_40_19 : (twoPlates red red red red grey blue grey red) = true := by decide +kernel
theorem eval_40_20 : (twoPlates red red red red grey blue grey blue) = true := by decide +kernel
theorem eval_40_21 : (twoPlates red red red red grey blue red grey) = true := by decide +kernel
theorem eval_40_22 : (twoPlates red red red red grey blue red red) = true := by decide +kernel
theorem eval_40_23 : (twoPlates red red red red grey blue red blue) = true := by decide +kernel
theorem eval_40_24 : (twoPlates red red red red grey blue blue grey) = true := by decide +kernel
theorem eval_40_25 : (twoPlates red red red red grey blue blue red) = true := by decide +kernel
theorem eval_40_26 : (twoPlates red red red red grey blue blue blue) = true := by decide +kernel
theorem eval_40_27 : (twoPlates red red red red red grey grey grey) = true := by decide +kernel
theorem eval_40_28 : (twoPlates red red red red red grey grey red) = true := by decide +kernel
theorem eval_40_29 : (twoPlates red red red red red grey grey blue) = true := by decide +kernel
theorem eval_40_30 : (twoPlates red red red red red grey red grey) = true := by decide +kernel
theorem eval_40_31 : (twoPlates red red red red red grey red red) = true := by decide +kernel
theorem eval_40_32 : (twoPlates red red red red red grey red blue) = true := by decide +kernel
theorem eval_40_33 : (twoPlates red red red red red grey blue grey) = true := by decide +kernel
theorem eval_40_34 : (twoPlates red red red red red grey blue red) = true := by decide +kernel
theorem eval_40_35 : (twoPlates red red red red red grey blue blue) = true := by decide +kernel
theorem eval_40_36 : (twoPlates red red red red red red grey grey) = true := by decide +kernel
theorem eval_40_37 : (twoPlates red red red red red red grey red) = true := by decide +kernel
theorem eval_40_38 : (twoPlates red red red red red red grey blue) = true := by decide +kernel
theorem eval_40_39 : (twoPlates red red red red red red red grey) = true := by decide +kernel
theorem eval_40_40 : (twoPlates red red red red red red red red) = true := by decide +kernel
theorem eval_40_41 : (twoPlates red red red red red red red blue) = true := by decide +kernel
theorem eval_40_42 : (twoPlates red red red red red red blue grey) = true := by decide +kernel
theorem eval_40_43 : (twoPlates red red red red red red blue red) = true := by decide +kernel
theorem eval_40_44 : (twoPlates red red red red red red blue blue) = true := by decide +kernel
theorem eval_40_45 : (twoPlates red red red red red blue grey grey) = true := by decide +kernel
theorem eval_40_46 : (twoPlates red red red red red blue grey red) = true := by decide +kernel
theorem eval_40_47 : (twoPlates red red red red red blue grey blue) = true := by decide +kernel
theorem eval_40_48 : (twoPlates red red red red red blue red grey) = true := by decide +kernel
theorem eval_40_49 : (twoPlates red red red red red blue red red) = true := by decide +kernel
theorem eval_40_50 : (twoPlates red red red red red blue red blue) = true := by decide +kernel
theorem eval_40_51 : (twoPlates red red red red red blue blue grey) = true := by decide +kernel
theorem eval_40_52 : (twoPlates red red red red red blue blue red) = true := by decide +kernel
theorem eval_40_53 : (twoPlates red red red red red blue blue blue) = true := by decide +kernel
theorem eval_40_54 : (twoPlates red red red red blue grey grey grey) = true := by decide +kernel
theorem eval_40_55 : (twoPlates red red red red blue grey grey red) = true := by decide +kernel
theorem eval_40_56 : (twoPlates red red red red blue grey grey blue) = true := by decide +kernel
theorem eval_40_57 : (twoPlates red red red red blue grey red grey) = true := by decide +kernel
theorem eval_40_58 : (twoPlates red red red red blue grey red red) = true := by decide +kernel
theorem eval_40_59 : (twoPlates red red red red blue grey red blue) = true := by decide +kernel
theorem eval_40_60 : (twoPlates red red red red blue grey blue grey) = true := by decide +kernel
theorem eval_40_61 : (twoPlates red red red red blue grey blue red) = true := by decide +kernel
theorem eval_40_62 : (twoPlates red red red red blue grey blue blue) = true := by decide +kernel
theorem eval_40_63 : (twoPlates red red red red blue red grey grey) = true := by decide +kernel
theorem eval_40_64 : (twoPlates red red red red blue red grey red) = true := by decide +kernel
theorem eval_40_65 : (twoPlates red red red red blue red grey blue) = true := by decide +kernel
theorem eval_40_66 : (twoPlates red red red red blue red red grey) = true := by decide +kernel
theorem eval_40_67 : (twoPlates red red red red blue red red red) = true := by decide +kernel
theorem eval_40_68 : (twoPlates red red red red blue red red blue) = true := by decide +kernel
theorem eval_40_69 : (twoPlates red red red red blue red blue grey) = true := by decide +kernel
theorem eval_40_70 : (twoPlates red red red red blue red blue red) = true := by decide +kernel
theorem eval_40_71 : (twoPlates red red red red blue red blue blue) = true := by decide +kernel
theorem eval_40_72 : (twoPlates red red red red blue blue grey grey) = true := by decide +kernel
theorem eval_40_73 : (twoPlates red red red red blue blue grey red) = true := by decide +kernel
theorem eval_40_74 : (twoPlates red red red red blue blue grey blue) = true := by decide +kernel
theorem eval_40_75 : (twoPlates red red red red blue blue red grey) = true := by decide +kernel
theorem eval_40_76 : (twoPlates red red red red blue blue red red) = true := by decide +kernel
theorem eval_40_77 : (twoPlates red red red red blue blue red blue) = true := by decide +kernel
theorem eval_40_78 : (twoPlates red red red red blue blue blue grey) = true := by decide +kernel
theorem eval_40_79 : (twoPlates red red red red blue blue blue red) = true := by decide +kernel
theorem eval_40_80 : (twoPlates red red red red blue blue blue blue) = true := by decide +kernel

theorem batch40 : batch red red red red = true := by
  apply join_colours
  intro i j k l
  cases i <;> cases j <;> cases k <;> cases l
  · exact eval_40_0
  · exact eval_40_1
  · exact eval_40_2
  · exact eval_40_3
  · exact eval_40_4
  · exact eval_40_5
  · exact eval_40_6
  · exact eval_40_7
  · exact eval_40_8
  · exact eval_40_9
  · exact eval_40_10
  · exact eval_40_11
  · exact eval_40_12
  · exact eval_40_13
  · exact eval_40_14
  · exact eval_40_15
  · exact eval_40_16
  · exact eval_40_17
  · exact eval_40_18
  · exact eval_40_19
  · exact eval_40_20
  · exact eval_40_21
  · exact eval_40_22
  · exact eval_40_23
  · exact eval_40_24
  · exact eval_40_25
  · exact eval_40_26
  · exact eval_40_27
  · exact eval_40_28
  · exact eval_40_29
  · exact eval_40_30
  · exact eval_40_31
  · exact eval_40_32
  · exact eval_40_33
  · exact eval_40_34
  · exact eval_40_35
  · exact eval_40_36
  · exact eval_40_37
  · exact eval_40_38
  · exact eval_40_39
  · exact eval_40_40
  · exact eval_40_41
  · exact eval_40_42
  · exact eval_40_43
  · exact eval_40_44
  · exact eval_40_45
  · exact eval_40_46
  · exact eval_40_47
  · exact eval_40_48
  · exact eval_40_49
  · exact eval_40_50
  · exact eval_40_51
  · exact eval_40_52
  · exact eval_40_53
  · exact eval_40_54
  · exact eval_40_55
  · exact eval_40_56
  · exact eval_40_57
  · exact eval_40_58
  · exact eval_40_59
  · exact eval_40_60
  · exact eval_40_61
  · exact eval_40_62
  · exact eval_40_63
  · exact eval_40_64
  · exact eval_40_65
  · exact eval_40_66
  · exact eval_40_67
  · exact eval_40_68
  · exact eval_40_69
  · exact eval_40_70
  · exact eval_40_71
  · exact eval_40_72
  · exact eval_40_73
  · exact eval_40_74
  · exact eval_40_75
  · exact eval_40_76
  · exact eval_40_77
  · exact eval_40_78
  · exact eval_40_79
  · exact eval_40_80

theorem eval_41_0 : (twoPlates red red red blue grey grey grey grey) = true := by decide +kernel
theorem eval_41_1 : (twoPlates red red red blue grey grey grey red) = true := by decide +kernel
theorem eval_41_2 : (twoPlates red red red blue grey grey grey blue) = true := by decide +kernel
theorem eval_41_3 : (twoPlates red red red blue grey grey red grey) = true := by decide +kernel
theorem eval_41_4 : (twoPlates red red red blue grey grey red red) = true := by decide +kernel
theorem eval_41_5 : (twoPlates red red red blue grey grey red blue) = true := by decide +kernel
theorem eval_41_6 : (twoPlates red red red blue grey grey blue grey) = true := by decide +kernel
theorem eval_41_7 : (twoPlates red red red blue grey grey blue red) = true := by decide +kernel
theorem eval_41_8 : (twoPlates red red red blue grey grey blue blue) = true := by decide +kernel
theorem eval_41_9 : (twoPlates red red red blue grey red grey grey) = true := by decide +kernel
theorem eval_41_10 : (twoPlates red red red blue grey red grey red) = true := by decide +kernel
theorem eval_41_11 : (twoPlates red red red blue grey red grey blue) = true := by decide +kernel
theorem eval_41_12 : (twoPlates red red red blue grey red red grey) = true := by decide +kernel
theorem eval_41_13 : (twoPlates red red red blue grey red red red) = true := by decide +kernel
theorem eval_41_14 : (twoPlates red red red blue grey red red blue) = true := by decide +kernel
theorem eval_41_15 : (twoPlates red red red blue grey red blue grey) = true := by decide +kernel
theorem eval_41_16 : (twoPlates red red red blue grey red blue red) = true := by decide +kernel
theorem eval_41_17 : (twoPlates red red red blue grey red blue blue) = true := by decide +kernel
theorem eval_41_18 : (twoPlates red red red blue grey blue grey grey) = true := by decide +kernel
theorem eval_41_19 : (twoPlates red red red blue grey blue grey red) = true := by decide +kernel
theorem eval_41_20 : (twoPlates red red red blue grey blue grey blue) = true := by decide +kernel
theorem eval_41_21 : (twoPlates red red red blue grey blue red grey) = true := by decide +kernel
theorem eval_41_22 : (twoPlates red red red blue grey blue red red) = true := by decide +kernel
theorem eval_41_23 : (twoPlates red red red blue grey blue red blue) = true := by decide +kernel
theorem eval_41_24 : (twoPlates red red red blue grey blue blue grey) = true := by decide +kernel
theorem eval_41_25 : (twoPlates red red red blue grey blue blue red) = true := by decide +kernel
theorem eval_41_26 : (twoPlates red red red blue grey blue blue blue) = true := by decide +kernel
theorem eval_41_27 : (twoPlates red red red blue red grey grey grey) = true := by decide +kernel
theorem eval_41_28 : (twoPlates red red red blue red grey grey red) = true := by decide +kernel
theorem eval_41_29 : (twoPlates red red red blue red grey grey blue) = true := by decide +kernel
theorem eval_41_30 : (twoPlates red red red blue red grey red grey) = true := by decide +kernel
theorem eval_41_31 : (twoPlates red red red blue red grey red red) = true := by decide +kernel
theorem eval_41_32 : (twoPlates red red red blue red grey red blue) = true := by decide +kernel
theorem eval_41_33 : (twoPlates red red red blue red grey blue grey) = true := by decide +kernel
theorem eval_41_34 : (twoPlates red red red blue red grey blue red) = true := by decide +kernel
theorem eval_41_35 : (twoPlates red red red blue red grey blue blue) = true := by decide +kernel
theorem eval_41_36 : (twoPlates red red red blue red red grey grey) = true := by decide +kernel
theorem eval_41_37 : (twoPlates red red red blue red red grey red) = true := by decide +kernel
theorem eval_41_38 : (twoPlates red red red blue red red grey blue) = true := by decide +kernel
theorem eval_41_39 : (twoPlates red red red blue red red red grey) = true := by decide +kernel
theorem eval_41_40 : (twoPlates red red red blue red red red red) = true := by decide +kernel
theorem eval_41_41 : (twoPlates red red red blue red red red blue) = true := by decide +kernel
theorem eval_41_42 : (twoPlates red red red blue red red blue grey) = true := by decide +kernel
theorem eval_41_43 : (twoPlates red red red blue red red blue red) = true := by decide +kernel
theorem eval_41_44 : (twoPlates red red red blue red red blue blue) = true := by decide +kernel
theorem eval_41_45 : (twoPlates red red red blue red blue grey grey) = true := by decide +kernel
theorem eval_41_46 : (twoPlates red red red blue red blue grey red) = true := by decide +kernel
theorem eval_41_47 : (twoPlates red red red blue red blue grey blue) = true := by decide +kernel
theorem eval_41_48 : (twoPlates red red red blue red blue red grey) = true := by decide +kernel
theorem eval_41_49 : (twoPlates red red red blue red blue red red) = true := by decide +kernel
theorem eval_41_50 : (twoPlates red red red blue red blue red blue) = true := by decide +kernel
theorem eval_41_51 : (twoPlates red red red blue red blue blue grey) = true := by decide +kernel
theorem eval_41_52 : (twoPlates red red red blue red blue blue red) = true := by decide +kernel
theorem eval_41_53 : (twoPlates red red red blue red blue blue blue) = true := by decide +kernel
theorem eval_41_54 : (twoPlates red red red blue blue grey grey grey) = true := by decide +kernel
theorem eval_41_55 : (twoPlates red red red blue blue grey grey red) = true := by decide +kernel
theorem eval_41_56 : (twoPlates red red red blue blue grey grey blue) = true := by decide +kernel
theorem eval_41_57 : (twoPlates red red red blue blue grey red grey) = true := by decide +kernel
theorem eval_41_58 : (twoPlates red red red blue blue grey red red) = true := by decide +kernel
theorem eval_41_59 : (twoPlates red red red blue blue grey red blue) = true := by decide +kernel
theorem eval_41_60 : (twoPlates red red red blue blue grey blue grey) = true := by decide +kernel
theorem eval_41_61 : (twoPlates red red red blue blue grey blue red) = true := by decide +kernel
theorem eval_41_62 : (twoPlates red red red blue blue grey blue blue) = true := by decide +kernel
theorem eval_41_63 : (twoPlates red red red blue blue red grey grey) = true := by decide +kernel
theorem eval_41_64 : (twoPlates red red red blue blue red grey red) = true := by decide +kernel
theorem eval_41_65 : (twoPlates red red red blue blue red grey blue) = true := by decide +kernel
theorem eval_41_66 : (twoPlates red red red blue blue red red grey) = true := by decide +kernel
theorem eval_41_67 : (twoPlates red red red blue blue red red red) = true := by decide +kernel
theorem eval_41_68 : (twoPlates red red red blue blue red red blue) = true := by decide +kernel
theorem eval_41_69 : (twoPlates red red red blue blue red blue grey) = true := by decide +kernel
theorem eval_41_70 : (twoPlates red red red blue blue red blue red) = true := by decide +kernel
theorem eval_41_71 : (twoPlates red red red blue blue red blue blue) = true := by decide +kernel
theorem eval_41_72 : (twoPlates red red red blue blue blue grey grey) = true := by decide +kernel
theorem eval_41_73 : (twoPlates red red red blue blue blue grey red) = true := by decide +kernel
theorem eval_41_74 : (twoPlates red red red blue blue blue grey blue) = true := by decide +kernel
theorem eval_41_75 : (twoPlates red red red blue blue blue red grey) = true := by decide +kernel
theorem eval_41_76 : (twoPlates red red red blue blue blue red red) = true := by decide +kernel
theorem eval_41_77 : (twoPlates red red red blue blue blue red blue) = true := by decide +kernel
theorem eval_41_78 : (twoPlates red red red blue blue blue blue grey) = true := by decide +kernel
theorem eval_41_79 : (twoPlates red red red blue blue blue blue red) = true := by decide +kernel
theorem eval_41_80 : (twoPlates red red red blue blue blue blue blue) = true := by decide +kernel

theorem batch41 : batch red red red blue = true := by
  apply join_colours
  intro i j k l
  cases i <;> cases j <;> cases k <;> cases l
  · exact eval_41_0
  · exact eval_41_1
  · exact eval_41_2
  · exact eval_41_3
  · exact eval_41_4
  · exact eval_41_5
  · exact eval_41_6
  · exact eval_41_7
  · exact eval_41_8
  · exact eval_41_9
  · exact eval_41_10
  · exact eval_41_11
  · exact eval_41_12
  · exact eval_41_13
  · exact eval_41_14
  · exact eval_41_15
  · exact eval_41_16
  · exact eval_41_17
  · exact eval_41_18
  · exact eval_41_19
  · exact eval_41_20
  · exact eval_41_21
  · exact eval_41_22
  · exact eval_41_23
  · exact eval_41_24
  · exact eval_41_25
  · exact eval_41_26
  · exact eval_41_27
  · exact eval_41_28
  · exact eval_41_29
  · exact eval_41_30
  · exact eval_41_31
  · exact eval_41_32
  · exact eval_41_33
  · exact eval_41_34
  · exact eval_41_35
  · exact eval_41_36
  · exact eval_41_37
  · exact eval_41_38
  · exact eval_41_39
  · exact eval_41_40
  · exact eval_41_41
  · exact eval_41_42
  · exact eval_41_43
  · exact eval_41_44
  · exact eval_41_45
  · exact eval_41_46
  · exact eval_41_47
  · exact eval_41_48
  · exact eval_41_49
  · exact eval_41_50
  · exact eval_41_51
  · exact eval_41_52
  · exact eval_41_53
  · exact eval_41_54
  · exact eval_41_55
  · exact eval_41_56
  · exact eval_41_57
  · exact eval_41_58
  · exact eval_41_59
  · exact eval_41_60
  · exact eval_41_61
  · exact eval_41_62
  · exact eval_41_63
  · exact eval_41_64
  · exact eval_41_65
  · exact eval_41_66
  · exact eval_41_67
  · exact eval_41_68
  · exact eval_41_69
  · exact eval_41_70
  · exact eval_41_71
  · exact eval_41_72
  · exact eval_41_73
  · exact eval_41_74
  · exact eval_41_75
  · exact eval_41_76
  · exact eval_41_77
  · exact eval_41_78
  · exact eval_41_79
  · exact eval_41_80

theorem batch42 : batch red red blue grey = true := by decide +kernel
theorem eval_43_0 : (allT fun l => twoPlates red red blue red grey grey grey l) = true := by decide +kernel
theorem eval_43_1 : (allT fun l => twoPlates red red blue red grey grey red l) = true := by decide +kernel
theorem eval_43_2 : (allT fun l => twoPlates red red blue red grey grey blue l) = true := by decide +kernel
theorem eval_43_3 : (allT fun l => twoPlates red red blue red grey red grey l) = true := by decide +kernel
theorem eval_43_4 : (allT fun l => twoPlates red red blue red grey red red l) = true := by decide +kernel
theorem eval_43_5 : (allT fun l => twoPlates red red blue red grey red blue l) = true := by decide +kernel
theorem eval_43_6 : (allT fun l => twoPlates red red blue red grey blue grey l) = true := by decide +kernel
theorem eval_43_7 : (allT fun l => twoPlates red red blue red grey blue red l) = true := by decide +kernel
theorem eval_43_8 : (allT fun l => twoPlates red red blue red grey blue blue l) = true := by decide +kernel
theorem eval_43_9 : (allT fun l => twoPlates red red blue red red grey grey l) = true := by decide +kernel
theorem eval_43_10 : (allT fun l => twoPlates red red blue red red grey red l) = true := by decide +kernel
theorem eval_43_11 : (allT fun l => twoPlates red red blue red red grey blue l) = true := by decide +kernel
theorem eval_43_12 : (allT fun l => twoPlates red red blue red red red grey l) = true := by decide +kernel
theorem eval_43_13 : (allT fun l => twoPlates red red blue red red red red l) = true := by decide +kernel
theorem eval_43_14 : (allT fun l => twoPlates red red blue red red red blue l) = true := by decide +kernel
theorem eval_43_15 : (allT fun l => twoPlates red red blue red red blue grey l) = true := by decide +kernel
theorem eval_43_16 : (allT fun l => twoPlates red red blue red red blue red l) = true := by decide +kernel
theorem eval_43_17 : (allT fun l => twoPlates red red blue red red blue blue l) = true := by decide +kernel
theorem eval_43_18 : (allT fun l => twoPlates red red blue red blue grey grey l) = true := by decide +kernel
theorem eval_43_19 : (allT fun l => twoPlates red red blue red blue grey red l) = true := by decide +kernel
theorem eval_43_20 : (allT fun l => twoPlates red red blue red blue grey blue l) = true := by decide +kernel
theorem eval_43_21 : (allT fun l => twoPlates red red blue red blue red grey l) = true := by decide +kernel
theorem eval_43_22 : (allT fun l => twoPlates red red blue red blue red red l) = true := by decide +kernel
theorem eval_43_23 : (allT fun l => twoPlates red red blue red blue red blue l) = true := by decide +kernel
theorem eval_43_24 : (allT fun l => twoPlates red red blue red blue blue grey l) = true := by decide +kernel
theorem eval_43_25 : (allT fun l => twoPlates red red blue red blue blue red l) = true := by decide +kernel
theorem eval_43_26 : (allT fun l => twoPlates red red blue red blue blue blue l) = true := by decide +kernel

theorem batch43 : batch red red blue red = true := by
  apply join_colours
  intro i j k l
  cases i <;> cases j <;> cases k
  · exact getT eval_43_0 l
  · exact getT eval_43_1 l
  · exact getT eval_43_2 l
  · exact getT eval_43_3 l
  · exact getT eval_43_4 l
  · exact getT eval_43_5 l
  · exact getT eval_43_6 l
  · exact getT eval_43_7 l
  · exact getT eval_43_8 l
  · exact getT eval_43_9 l
  · exact getT eval_43_10 l
  · exact getT eval_43_11 l
  · exact getT eval_43_12 l
  · exact getT eval_43_13 l
  · exact getT eval_43_14 l
  · exact getT eval_43_15 l
  · exact getT eval_43_16 l
  · exact getT eval_43_17 l
  · exact getT eval_43_18 l
  · exact getT eval_43_19 l
  · exact getT eval_43_20 l
  · exact getT eval_43_21 l
  · exact getT eval_43_22 l
  · exact getT eval_43_23 l
  · exact getT eval_43_24 l
  · exact getT eval_43_25 l
  · exact getT eval_43_26 l

theorem eval_44_0 : (twoPlates red red blue blue grey grey grey grey) = true := by decide +kernel
theorem eval_44_1 : (twoPlates red red blue blue grey grey grey red) = true := by decide +kernel
theorem eval_44_2 : (twoPlates red red blue blue grey grey grey blue) = true := by decide +kernel
theorem eval_44_3 : (twoPlates red red blue blue grey grey red grey) = true := by decide +kernel
theorem eval_44_4 : (twoPlates red red blue blue grey grey red red) = true := by decide +kernel
theorem eval_44_5 : (twoPlates red red blue blue grey grey red blue) = true := by decide +kernel
theorem eval_44_6 : (twoPlates red red blue blue grey grey blue grey) = true := by decide +kernel
theorem eval_44_7 : (twoPlates red red blue blue grey grey blue red) = true := by decide +kernel
theorem eval_44_8 : (twoPlates red red blue blue grey grey blue blue) = true := by decide +kernel
theorem eval_44_9 : (twoPlates red red blue blue grey red grey grey) = true := by decide +kernel
theorem eval_44_10 : (twoPlates red red blue blue grey red grey red) = true := by decide +kernel
theorem eval_44_11 : (twoPlates red red blue blue grey red grey blue) = true := by decide +kernel
theorem eval_44_12 : (twoPlates red red blue blue grey red red grey) = true := by decide +kernel
theorem eval_44_13 : (twoPlates red red blue blue grey red red red) = true := by decide +kernel
theorem eval_44_14 : (twoPlates red red blue blue grey red red blue) = true := by decide +kernel
theorem eval_44_15 : (twoPlates red red blue blue grey red blue grey) = true := by decide +kernel
theorem eval_44_16 : (twoPlates red red blue blue grey red blue red) = true := by decide +kernel
theorem eval_44_17 : (twoPlates red red blue blue grey red blue blue) = true := by decide +kernel
theorem eval_44_18 : (twoPlates red red blue blue grey blue grey grey) = true := by decide +kernel
theorem eval_44_19 : (twoPlates red red blue blue grey blue grey red) = true := by decide +kernel
theorem eval_44_20 : (twoPlates red red blue blue grey blue grey blue) = true := by decide +kernel
theorem eval_44_21 : (twoPlates red red blue blue grey blue red grey) = true := by decide +kernel
theorem eval_44_22 : (twoPlates red red blue blue grey blue red red) = true := by decide +kernel
theorem eval_44_23 : (twoPlates red red blue blue grey blue red blue) = true := by decide +kernel
theorem eval_44_24 : (twoPlates red red blue blue grey blue blue grey) = true := by decide +kernel
theorem eval_44_25 : (twoPlates red red blue blue grey blue blue red) = true := by decide +kernel
theorem eval_44_26 : (twoPlates red red blue blue grey blue blue blue) = true := by decide +kernel
theorem eval_44_27 : (twoPlates red red blue blue red grey grey grey) = true := by decide +kernel
theorem eval_44_28 : (twoPlates red red blue blue red grey grey red) = true := by decide +kernel
theorem eval_44_29 : (twoPlates red red blue blue red grey grey blue) = true := by decide +kernel
theorem eval_44_30 : (twoPlates red red blue blue red grey red grey) = true := by decide +kernel
theorem eval_44_31 : (twoPlates red red blue blue red grey red red) = true := by decide +kernel
theorem eval_44_32 : (twoPlates red red blue blue red grey red blue) = true := by decide +kernel
theorem eval_44_33 : (twoPlates red red blue blue red grey blue grey) = true := by decide +kernel
theorem eval_44_34 : (twoPlates red red blue blue red grey blue red) = true := by decide +kernel
theorem eval_44_35 : (twoPlates red red blue blue red grey blue blue) = true := by decide +kernel
theorem eval_44_36 : (twoPlates red red blue blue red red grey grey) = true := by decide +kernel
theorem eval_44_37 : (twoPlates red red blue blue red red grey red) = true := by decide +kernel
theorem eval_44_38 : (twoPlates red red blue blue red red grey blue) = true := by decide +kernel
theorem eval_44_39 : (twoPlates red red blue blue red red red grey) = true := by decide +kernel
theorem eval_44_40 : (twoPlates red red blue blue red red red red) = true := by decide +kernel
theorem eval_44_41 : (twoPlates red red blue blue red red red blue) = true := by decide +kernel
theorem eval_44_42 : (twoPlates red red blue blue red red blue grey) = true := by decide +kernel
theorem eval_44_43 : (twoPlates red red blue blue red red blue red) = true := by decide +kernel
theorem eval_44_44 : (twoPlates red red blue blue red red blue blue) = true := by decide +kernel
theorem eval_44_45 : (twoPlates red red blue blue red blue grey grey) = true := by decide +kernel
theorem eval_44_46 : (twoPlates red red blue blue red blue grey red) = true := by decide +kernel
theorem eval_44_47 : (twoPlates red red blue blue red blue grey blue) = true := by decide +kernel
theorem eval_44_48 : (twoPlates red red blue blue red blue red grey) = true := by decide +kernel
theorem eval_44_49 : (twoPlates red red blue blue red blue red red) = true := by decide +kernel
theorem eval_44_50 : (twoPlates red red blue blue red blue red blue) = true := by decide +kernel
theorem eval_44_51 : (twoPlates red red blue blue red blue blue grey) = true := by decide +kernel
theorem eval_44_52 : (twoPlates red red blue blue red blue blue red) = true := by decide +kernel
theorem eval_44_53 : (twoPlates red red blue blue red blue blue blue) = true := by decide +kernel
theorem eval_44_54 : (twoPlates red red blue blue blue grey grey grey) = true := by decide +kernel
theorem eval_44_55 : (twoPlates red red blue blue blue grey grey red) = true := by decide +kernel
theorem eval_44_56 : (twoPlates red red blue blue blue grey grey blue) = true := by decide +kernel
theorem eval_44_57 : (twoPlates red red blue blue blue grey red grey) = true := by decide +kernel
theorem eval_44_58 : (twoPlates red red blue blue blue grey red red) = true := by decide +kernel
theorem eval_44_59 : (twoPlates red red blue blue blue grey red blue) = true := by decide +kernel
theorem eval_44_60 : (twoPlates red red blue blue blue grey blue grey) = true := by decide +kernel
theorem eval_44_61 : (twoPlates red red blue blue blue grey blue red) = true := by decide +kernel
theorem eval_44_62 : (twoPlates red red blue blue blue grey blue blue) = true := by decide +kernel
theorem eval_44_63 : (twoPlates red red blue blue blue red grey grey) = true := by decide +kernel
theorem eval_44_64 : (twoPlates red red blue blue blue red grey red) = true := by decide +kernel
theorem eval_44_65 : (twoPlates red red blue blue blue red grey blue) = true := by decide +kernel
theorem eval_44_66 : (twoPlates red red blue blue blue red red grey) = true := by decide +kernel
theorem eval_44_67 : (twoPlates red red blue blue blue red red red) = true := by decide +kernel
theorem eval_44_68 : (twoPlates red red blue blue blue red red blue) = true := by decide +kernel
theorem eval_44_69 : (twoPlates red red blue blue blue red blue grey) = true := by decide +kernel
theorem eval_44_70 : (twoPlates red red blue blue blue red blue red) = true := by decide +kernel
theorem eval_44_71 : (twoPlates red red blue blue blue red blue blue) = true := by decide +kernel
theorem eval_44_72 : (twoPlates red red blue blue blue blue grey grey) = true := by decide +kernel
theorem eval_44_73 : (twoPlates red red blue blue blue blue grey red) = true := by decide +kernel
theorem eval_44_74 : (twoPlates red red blue blue blue blue grey blue) = true := by decide +kernel
theorem eval_44_75 : (twoPlates red red blue blue blue blue red grey) = true := by decide +kernel
theorem eval_44_76 : (twoPlates red red blue blue blue blue red red) = true := by decide +kernel
theorem eval_44_77 : (twoPlates red red blue blue blue blue red blue) = true := by decide +kernel
theorem eval_44_78 : (twoPlates red red blue blue blue blue blue grey) = true := by decide +kernel
theorem eval_44_79 : (twoPlates red red blue blue blue blue blue red) = true := by decide +kernel
theorem eval_44_80 : (twoPlates red red blue blue blue blue blue blue) = true := by decide +kernel

theorem batch44 : batch red red blue blue = true := by
  apply join_colours
  intro i j k l
  cases i <;> cases j <;> cases k <;> cases l
  · exact eval_44_0
  · exact eval_44_1
  · exact eval_44_2
  · exact eval_44_3
  · exact eval_44_4
  · exact eval_44_5
  · exact eval_44_6
  · exact eval_44_7
  · exact eval_44_8
  · exact eval_44_9
  · exact eval_44_10
  · exact eval_44_11
  · exact eval_44_12
  · exact eval_44_13
  · exact eval_44_14
  · exact eval_44_15
  · exact eval_44_16
  · exact eval_44_17
  · exact eval_44_18
  · exact eval_44_19
  · exact eval_44_20
  · exact eval_44_21
  · exact eval_44_22
  · exact eval_44_23
  · exact eval_44_24
  · exact eval_44_25
  · exact eval_44_26
  · exact eval_44_27
  · exact eval_44_28
  · exact eval_44_29
  · exact eval_44_30
  · exact eval_44_31
  · exact eval_44_32
  · exact eval_44_33
  · exact eval_44_34
  · exact eval_44_35
  · exact eval_44_36
  · exact eval_44_37
  · exact eval_44_38
  · exact eval_44_39
  · exact eval_44_40
  · exact eval_44_41
  · exact eval_44_42
  · exact eval_44_43
  · exact eval_44_44
  · exact eval_44_45
  · exact eval_44_46
  · exact eval_44_47
  · exact eval_44_48
  · exact eval_44_49
  · exact eval_44_50
  · exact eval_44_51
  · exact eval_44_52
  · exact eval_44_53
  · exact eval_44_54
  · exact eval_44_55
  · exact eval_44_56
  · exact eval_44_57
  · exact eval_44_58
  · exact eval_44_59
  · exact eval_44_60
  · exact eval_44_61
  · exact eval_44_62
  · exact eval_44_63
  · exact eval_44_64
  · exact eval_44_65
  · exact eval_44_66
  · exact eval_44_67
  · exact eval_44_68
  · exact eval_44_69
  · exact eval_44_70
  · exact eval_44_71
  · exact eval_44_72
  · exact eval_44_73
  · exact eval_44_74
  · exact eval_44_75
  · exact eval_44_76
  · exact eval_44_77
  · exact eval_44_78
  · exact eval_44_79
  · exact eval_44_80

theorem batch45 : batch red blue grey grey = true := by decide +kernel
theorem batch46 : batch red blue grey red = true := by decide +kernel
theorem eval_47_0 : (allT fun k => allT fun l => twoPlates red blue grey blue grey grey k l) = true := by decide +kernel
theorem eval_47_1 : (allT fun k => allT fun l => twoPlates red blue grey blue grey red k l) = true := by decide +kernel
theorem eval_47_2 : (allT fun k => allT fun l => twoPlates red blue grey blue grey blue k l) = true := by decide +kernel
theorem eval_47_3 : (allT fun k => allT fun l => twoPlates red blue grey blue red grey k l) = true := by decide +kernel
theorem eval_47_4 : (allT fun k => allT fun l => twoPlates red blue grey blue red red k l) = true := by decide +kernel
theorem eval_47_5 : (allT fun k => allT fun l => twoPlates red blue grey blue red blue k l) = true := by decide +kernel
theorem eval_47_6 : (allT fun k => allT fun l => twoPlates red blue grey blue blue grey k l) = true := by decide +kernel
theorem eval_47_7 : (allT fun k => allT fun l => twoPlates red blue grey blue blue red k l) = true := by decide +kernel
theorem eval_47_8 : (allT fun k => allT fun l => twoPlates red blue grey blue blue blue k l) = true := by decide +kernel

theorem batch47 : batch red blue grey blue = true := by
  apply join_colours
  intro i j k l
  cases i <;> cases j
  · exact getT (getT eval_47_0 k) l
  · exact getT (getT eval_47_1 k) l
  · exact getT (getT eval_47_2 k) l
  · exact getT (getT eval_47_3 k) l
  · exact getT (getT eval_47_4 k) l
  · exact getT (getT eval_47_5 k) l
  · exact getT (getT eval_47_6 k) l
  · exact getT (getT eval_47_7 k) l
  · exact getT (getT eval_47_8 k) l

theorem batch48 : batch red blue red grey = true := by decide +kernel
theorem eval_49_0 : (twoPlates red blue red red grey grey grey grey) = true := by decide +kernel
theorem eval_49_1 : (twoPlates red blue red red grey grey grey red) = true := by decide +kernel
theorem eval_49_2 : (twoPlates red blue red red grey grey grey blue) = true := by decide +kernel
theorem eval_49_3 : (twoPlates red blue red red grey grey red grey) = true := by decide +kernel
theorem eval_49_4 : (twoPlates red blue red red grey grey red red) = true := by decide +kernel
theorem eval_49_5 : (twoPlates red blue red red grey grey red blue) = true := by decide +kernel
theorem eval_49_6 : (twoPlates red blue red red grey grey blue grey) = true := by decide +kernel
theorem eval_49_7 : (twoPlates red blue red red grey grey blue red) = true := by decide +kernel
theorem eval_49_8 : (twoPlates red blue red red grey grey blue blue) = true := by decide +kernel
theorem eval_49_9 : (twoPlates red blue red red grey red grey grey) = true := by decide +kernel
theorem eval_49_10 : (twoPlates red blue red red grey red grey red) = true := by decide +kernel
theorem eval_49_11 : (twoPlates red blue red red grey red grey blue) = true := by decide +kernel
theorem eval_49_12 : (twoPlates red blue red red grey red red grey) = true := by decide +kernel
theorem eval_49_13 : (twoPlates red blue red red grey red red red) = true := by decide +kernel
theorem eval_49_14 : (twoPlates red blue red red grey red red blue) = true := by decide +kernel
theorem eval_49_15 : (twoPlates red blue red red grey red blue grey) = true := by decide +kernel
theorem eval_49_16 : (twoPlates red blue red red grey red blue red) = true := by decide +kernel
theorem eval_49_17 : (twoPlates red blue red red grey red blue blue) = true := by decide +kernel
theorem eval_49_18 : (twoPlates red blue red red grey blue grey grey) = true := by decide +kernel
theorem eval_49_19 : (twoPlates red blue red red grey blue grey red) = true := by decide +kernel
theorem eval_49_20 : (twoPlates red blue red red grey blue grey blue) = true := by decide +kernel
theorem eval_49_21 : (twoPlates red blue red red grey blue red grey) = true := by decide +kernel
theorem eval_49_22 : (twoPlates red blue red red grey blue red red) = true := by decide +kernel
theorem eval_49_23 : (twoPlates red blue red red grey blue red blue) = true := by decide +kernel
theorem eval_49_24 : (twoPlates red blue red red grey blue blue grey) = true := by decide +kernel
theorem eval_49_25 : (twoPlates red blue red red grey blue blue red) = true := by decide +kernel
theorem eval_49_26 : (twoPlates red blue red red grey blue blue blue) = true := by decide +kernel
theorem eval_49_27 : (twoPlates red blue red red red grey grey grey) = true := by decide +kernel
theorem eval_49_28 : (twoPlates red blue red red red grey grey red) = true := by decide +kernel
theorem eval_49_29 : (twoPlates red blue red red red grey grey blue) = true := by decide +kernel
theorem eval_49_30 : (twoPlates red blue red red red grey red grey) = true := by decide +kernel
theorem eval_49_31 : (twoPlates red blue red red red grey red red) = true := by decide +kernel
theorem eval_49_32 : (twoPlates red blue red red red grey red blue) = true := by decide +kernel
theorem eval_49_33 : (twoPlates red blue red red red grey blue grey) = true := by decide +kernel
theorem eval_49_34 : (twoPlates red blue red red red grey blue red) = true := by decide +kernel
theorem eval_49_35 : (twoPlates red blue red red red grey blue blue) = true := by decide +kernel
theorem eval_49_36 : (twoPlates red blue red red red red grey grey) = true := by decide +kernel
theorem eval_49_37 : (twoPlates red blue red red red red grey red) = true := by decide +kernel
theorem eval_49_38 : (twoPlates red blue red red red red grey blue) = true := by decide +kernel
theorem eval_49_39 : (twoPlates red blue red red red red red grey) = true := by decide +kernel
theorem eval_49_40 : (twoPlates red blue red red red red red red) = true := by decide +kernel
theorem eval_49_41 : (twoPlates red blue red red red red red blue) = true := by decide +kernel
theorem eval_49_42 : (twoPlates red blue red red red red blue grey) = true := by decide +kernel
theorem eval_49_43 : (twoPlates red blue red red red red blue red) = true := by decide +kernel
theorem eval_49_44 : (twoPlates red blue red red red red blue blue) = true := by decide +kernel
theorem eval_49_45 : (twoPlates red blue red red red blue grey grey) = true := by decide +kernel
theorem eval_49_46 : (twoPlates red blue red red red blue grey red) = true := by decide +kernel
theorem eval_49_47 : (twoPlates red blue red red red blue grey blue) = true := by decide +kernel
theorem eval_49_48 : (twoPlates red blue red red red blue red grey) = true := by decide +kernel
theorem eval_49_49 : (twoPlates red blue red red red blue red red) = true := by decide +kernel
theorem eval_49_50 : (twoPlates red blue red red red blue red blue) = true := by decide +kernel
theorem eval_49_51 : (twoPlates red blue red red red blue blue grey) = true := by decide +kernel
theorem eval_49_52 : (twoPlates red blue red red red blue blue red) = true := by decide +kernel
theorem eval_49_53 : (twoPlates red blue red red red blue blue blue) = true := by decide +kernel
theorem eval_49_54 : (twoPlates red blue red red blue grey grey grey) = true := by decide +kernel
theorem eval_49_55 : (twoPlates red blue red red blue grey grey red) = true := by decide +kernel
theorem eval_49_56 : (twoPlates red blue red red blue grey grey blue) = true := by decide +kernel
theorem eval_49_57 : (twoPlates red blue red red blue grey red grey) = true := by decide +kernel
theorem eval_49_58 : (twoPlates red blue red red blue grey red red) = true := by decide +kernel
theorem eval_49_59 : (twoPlates red blue red red blue grey red blue) = true := by decide +kernel
theorem eval_49_60 : (twoPlates red blue red red blue grey blue grey) = true := by decide +kernel
theorem eval_49_61 : (twoPlates red blue red red blue grey blue red) = true := by decide +kernel
theorem eval_49_62 : (twoPlates red blue red red blue grey blue blue) = true := by decide +kernel
theorem eval_49_63 : (twoPlates red blue red red blue red grey grey) = true := by decide +kernel
theorem eval_49_64 : (twoPlates red blue red red blue red grey red) = true := by decide +kernel
theorem eval_49_65 : (twoPlates red blue red red blue red grey blue) = true := by decide +kernel
theorem eval_49_66 : (twoPlates red blue red red blue red red grey) = true := by decide +kernel
theorem eval_49_67 : (twoPlates red blue red red blue red red red) = true := by decide +kernel
theorem eval_49_68 : (twoPlates red blue red red blue red red blue) = true := by decide +kernel
theorem eval_49_69 : (twoPlates red blue red red blue red blue grey) = true := by decide +kernel
theorem eval_49_70 : (twoPlates red blue red red blue red blue red) = true := by decide +kernel
theorem eval_49_71 : (twoPlates red blue red red blue red blue blue) = true := by decide +kernel
theorem eval_49_72 : (twoPlates red blue red red blue blue grey grey) = true := by decide +kernel
theorem eval_49_73 : (twoPlates red blue red red blue blue grey red) = true := by decide +kernel
theorem eval_49_74 : (twoPlates red blue red red blue blue grey blue) = true := by decide +kernel
theorem eval_49_75 : (twoPlates red blue red red blue blue red grey) = true := by decide +kernel
theorem eval_49_76 : (twoPlates red blue red red blue blue red red) = true := by decide +kernel
theorem eval_49_77 : (twoPlates red blue red red blue blue red blue) = true := by decide +kernel
theorem eval_49_78 : (twoPlates red blue red red blue blue blue grey) = true := by decide +kernel
theorem eval_49_79 : (twoPlates red blue red red blue blue blue red) = true := by decide +kernel
theorem eval_49_80 : (twoPlates red blue red red blue blue blue blue) = true := by decide +kernel

theorem batch49 : batch red blue red red = true := by
  apply join_colours
  intro i j k l
  cases i <;> cases j <;> cases k <;> cases l
  · exact eval_49_0
  · exact eval_49_1
  · exact eval_49_2
  · exact eval_49_3
  · exact eval_49_4
  · exact eval_49_5
  · exact eval_49_6
  · exact eval_49_7
  · exact eval_49_8
  · exact eval_49_9
  · exact eval_49_10
  · exact eval_49_11
  · exact eval_49_12
  · exact eval_49_13
  · exact eval_49_14
  · exact eval_49_15
  · exact eval_49_16
  · exact eval_49_17
  · exact eval_49_18
  · exact eval_49_19
  · exact eval_49_20
  · exact eval_49_21
  · exact eval_49_22
  · exact eval_49_23
  · exact eval_49_24
  · exact eval_49_25
  · exact eval_49_26
  · exact eval_49_27
  · exact eval_49_28
  · exact eval_49_29
  · exact eval_49_30
  · exact eval_49_31
  · exact eval_49_32
  · exact eval_49_33
  · exact eval_49_34
  · exact eval_49_35
  · exact eval_49_36
  · exact eval_49_37
  · exact eval_49_38
  · exact eval_49_39
  · exact eval_49_40
  · exact eval_49_41
  · exact eval_49_42
  · exact eval_49_43
  · exact eval_49_44
  · exact eval_49_45
  · exact eval_49_46
  · exact eval_49_47
  · exact eval_49_48
  · exact eval_49_49
  · exact eval_49_50
  · exact eval_49_51
  · exact eval_49_52
  · exact eval_49_53
  · exact eval_49_54
  · exact eval_49_55
  · exact eval_49_56
  · exact eval_49_57
  · exact eval_49_58
  · exact eval_49_59
  · exact eval_49_60
  · exact eval_49_61
  · exact eval_49_62
  · exact eval_49_63
  · exact eval_49_64
  · exact eval_49_65
  · exact eval_49_66
  · exact eval_49_67
  · exact eval_49_68
  · exact eval_49_69
  · exact eval_49_70
  · exact eval_49_71
  · exact eval_49_72
  · exact eval_49_73
  · exact eval_49_74
  · exact eval_49_75
  · exact eval_49_76
  · exact eval_49_77
  · exact eval_49_78
  · exact eval_49_79
  · exact eval_49_80

theorem eval_50_0 : (twoPlates red blue red blue grey grey grey grey) = true := by decide +kernel
theorem eval_50_1 : (twoPlates red blue red blue grey grey grey red) = true := by decide +kernel
theorem eval_50_2 : (twoPlates red blue red blue grey grey grey blue) = true := by decide +kernel
theorem eval_50_3 : (twoPlates red blue red blue grey grey red grey) = true := by decide +kernel
theorem eval_50_4 : (twoPlates red blue red blue grey grey red red) = true := by decide +kernel
theorem eval_50_5 : (twoPlates red blue red blue grey grey red blue) = true := by decide +kernel
theorem eval_50_6 : (twoPlates red blue red blue grey grey blue grey) = true := by decide +kernel
theorem eval_50_7 : (twoPlates red blue red blue grey grey blue red) = true := by decide +kernel
theorem eval_50_8 : (twoPlates red blue red blue grey grey blue blue) = true := by decide +kernel
theorem eval_50_9 : (twoPlates red blue red blue grey red grey grey) = true := by decide +kernel
theorem eval_50_10 : (twoPlates red blue red blue grey red grey red) = true := by decide +kernel
theorem eval_50_11 : (twoPlates red blue red blue grey red grey blue) = true := by decide +kernel
theorem eval_50_12 : (twoPlates red blue red blue grey red red grey) = true := by decide +kernel
theorem eval_50_13 : (twoPlates red blue red blue grey red red red) = true := by decide +kernel
theorem eval_50_14 : (twoPlates red blue red blue grey red red blue) = true := by decide +kernel
theorem eval_50_15 : (twoPlates red blue red blue grey red blue grey) = true := by decide +kernel
theorem eval_50_16 : (twoPlates red blue red blue grey red blue red) = true := by decide +kernel
theorem eval_50_17 : (twoPlates red blue red blue grey red blue blue) = true := by decide +kernel
theorem eval_50_18 : (twoPlates red blue red blue grey blue grey grey) = true := by decide +kernel
theorem eval_50_19 : (twoPlates red blue red blue grey blue grey red) = true := by decide +kernel
theorem eval_50_20 : (twoPlates red blue red blue grey blue grey blue) = true := by decide +kernel
theorem eval_50_21 : (twoPlates red blue red blue grey blue red grey) = true := by decide +kernel
theorem eval_50_22 : (twoPlates red blue red blue grey blue red red) = true := by decide +kernel
theorem eval_50_23 : (twoPlates red blue red blue grey blue red blue) = true := by decide +kernel
theorem eval_50_24 : (twoPlates red blue red blue grey blue blue grey) = true := by decide +kernel
theorem eval_50_25 : (twoPlates red blue red blue grey blue blue red) = true := by decide +kernel
theorem eval_50_26 : (twoPlates red blue red blue grey blue blue blue) = true := by decide +kernel
theorem eval_50_27 : (twoPlates red blue red blue red grey grey grey) = true := by decide +kernel
theorem eval_50_28 : (twoPlates red blue red blue red grey grey red) = true := by decide +kernel
theorem eval_50_29 : (twoPlates red blue red blue red grey grey blue) = true := by decide +kernel
theorem eval_50_30 : (twoPlates red blue red blue red grey red grey) = true := by decide +kernel
theorem eval_50_31 : (twoPlates red blue red blue red grey red red) = true := by decide +kernel
theorem eval_50_32 : (twoPlates red blue red blue red grey red blue) = true := by decide +kernel
theorem eval_50_33 : (twoPlates red blue red blue red grey blue grey) = true := by decide +kernel
theorem eval_50_34 : (twoPlates red blue red blue red grey blue red) = true := by decide +kernel
theorem eval_50_35 : (twoPlates red blue red blue red grey blue blue) = true := by decide +kernel
theorem eval_50_36 : (twoPlates red blue red blue red red grey grey) = true := by decide +kernel
theorem eval_50_37 : (twoPlates red blue red blue red red grey red) = true := by decide +kernel
theorem eval_50_38 : (twoPlates red blue red blue red red grey blue) = true := by decide +kernel
theorem eval_50_39 : (twoPlates red blue red blue red red red grey) = true := by decide +kernel
theorem eval_50_40 : (twoPlates red blue red blue red red red red) = true := by decide +kernel
theorem eval_50_41 : (twoPlates red blue red blue red red red blue) = true := by decide +kernel
theorem eval_50_42 : (twoPlates red blue red blue red red blue grey) = true := by decide +kernel
theorem eval_50_43 : (twoPlates red blue red blue red red blue red) = true := by decide +kernel
theorem eval_50_44 : (twoPlates red blue red blue red red blue blue) = true := by decide +kernel
theorem eval_50_45 : (twoPlates red blue red blue red blue grey grey) = true := by decide +kernel
theorem eval_50_46 : (twoPlates red blue red blue red blue grey red) = true := by decide +kernel
theorem eval_50_47 : (twoPlates red blue red blue red blue grey blue) = true := by decide +kernel
theorem eval_50_48 : (twoPlates red blue red blue red blue red grey) = true := by decide +kernel
theorem eval_50_49 : (twoPlates red blue red blue red blue red red) = true := by decide +kernel
theorem eval_50_50 : (twoPlates red blue red blue red blue red blue) = true := by decide +kernel
theorem eval_50_51 : (twoPlates red blue red blue red blue blue grey) = true := by decide +kernel
theorem eval_50_52 : (twoPlates red blue red blue red blue blue red) = true := by decide +kernel
theorem eval_50_53 : (twoPlates red blue red blue red blue blue blue) = true := by decide +kernel
theorem eval_50_54 : (twoPlates red blue red blue blue grey grey grey) = true := by decide +kernel
theorem eval_50_55 : (twoPlates red blue red blue blue grey grey red) = true := by decide +kernel
theorem eval_50_56 : (twoPlates red blue red blue blue grey grey blue) = true := by decide +kernel
theorem eval_50_57 : (twoPlates red blue red blue blue grey red grey) = true := by decide +kernel
theorem eval_50_58 : (twoPlates red blue red blue blue grey red red) = true := by decide +kernel
theorem eval_50_59 : (twoPlates red blue red blue blue grey red blue) = true := by decide +kernel
theorem eval_50_60 : (twoPlates red blue red blue blue grey blue grey) = true := by decide +kernel
theorem eval_50_61 : (twoPlates red blue red blue blue grey blue red) = true := by decide +kernel
theorem eval_50_62 : (twoPlates red blue red blue blue grey blue blue) = true := by decide +kernel
theorem eval_50_63 : (twoPlates red blue red blue blue red grey grey) = true := by decide +kernel
theorem eval_50_64 : (twoPlates red blue red blue blue red grey red) = true := by decide +kernel
theorem eval_50_65 : (twoPlates red blue red blue blue red grey blue) = true := by decide +kernel
theorem eval_50_66 : (twoPlates red blue red blue blue red red grey) = true := by decide +kernel
theorem eval_50_67 : (twoPlates red blue red blue blue red red red) = true := by decide +kernel
theorem eval_50_68 : (twoPlates red blue red blue blue red red blue) = true := by decide +kernel
theorem eval_50_69 : (twoPlates red blue red blue blue red blue grey) = true := by decide +kernel
theorem eval_50_70 : (twoPlates red blue red blue blue red blue red) = true := by decide +kernel
theorem eval_50_71 : (twoPlates red blue red blue blue red blue blue) = true := by decide +kernel
theorem eval_50_72 : (twoPlates red blue red blue blue blue grey grey) = true := by decide +kernel
theorem eval_50_73 : (twoPlates red blue red blue blue blue grey red) = true := by decide +kernel
theorem eval_50_74 : (twoPlates red blue red blue blue blue grey blue) = true := by decide +kernel
theorem eval_50_75 : (twoPlates red blue red blue blue blue red grey) = true := by decide +kernel
theorem eval_50_76 : (twoPlates red blue red blue blue blue red red) = true := by decide +kernel
theorem eval_50_77 : (twoPlates red blue red blue blue blue red blue) = true := by decide +kernel
theorem eval_50_78 : (twoPlates red blue red blue blue blue blue grey) = true := by decide +kernel
theorem eval_50_79 : (twoPlates red blue red blue blue blue blue red) = true := by decide +kernel
theorem eval_50_80 : (twoPlates red blue red blue blue blue blue blue) = true := by decide +kernel

theorem batch50 : batch red blue red blue = true := by
  apply join_colours
  intro i j k l
  cases i <;> cases j <;> cases k <;> cases l
  · exact eval_50_0
  · exact eval_50_1
  · exact eval_50_2
  · exact eval_50_3
  · exact eval_50_4
  · exact eval_50_5
  · exact eval_50_6
  · exact eval_50_7
  · exact eval_50_8
  · exact eval_50_9
  · exact eval_50_10
  · exact eval_50_11
  · exact eval_50_12
  · exact eval_50_13
  · exact eval_50_14
  · exact eval_50_15
  · exact eval_50_16
  · exact eval_50_17
  · exact eval_50_18
  · exact eval_50_19
  · exact eval_50_20
  · exact eval_50_21
  · exact eval_50_22
  · exact eval_50_23
  · exact eval_50_24
  · exact eval_50_25
  · exact eval_50_26
  · exact eval_50_27
  · exact eval_50_28
  · exact eval_50_29
  · exact eval_50_30
  · exact eval_50_31
  · exact eval_50_32
  · exact eval_50_33
  · exact eval_50_34
  · exact eval_50_35
  · exact eval_50_36
  · exact eval_50_37
  · exact eval_50_38
  · exact eval_50_39
  · exact eval_50_40
  · exact eval_50_41
  · exact eval_50_42
  · exact eval_50_43
  · exact eval_50_44
  · exact eval_50_45
  · exact eval_50_46
  · exact eval_50_47
  · exact eval_50_48
  · exact eval_50_49
  · exact eval_50_50
  · exact eval_50_51
  · exact eval_50_52
  · exact eval_50_53
  · exact eval_50_54
  · exact eval_50_55
  · exact eval_50_56
  · exact eval_50_57
  · exact eval_50_58
  · exact eval_50_59
  · exact eval_50_60
  · exact eval_50_61
  · exact eval_50_62
  · exact eval_50_63
  · exact eval_50_64
  · exact eval_50_65
  · exact eval_50_66
  · exact eval_50_67
  · exact eval_50_68
  · exact eval_50_69
  · exact eval_50_70
  · exact eval_50_71
  · exact eval_50_72
  · exact eval_50_73
  · exact eval_50_74
  · exact eval_50_75
  · exact eval_50_76
  · exact eval_50_77
  · exact eval_50_78
  · exact eval_50_79
  · exact eval_50_80

theorem batch51 : batch red blue blue grey = true := by decide +kernel
theorem eval_52_0 : (allT fun l => twoPlates red blue blue red grey grey grey l) = true := by decide +kernel
theorem eval_52_1 : (allT fun l => twoPlates red blue blue red grey grey red l) = true := by decide +kernel
theorem eval_52_2 : (allT fun l => twoPlates red blue blue red grey grey blue l) = true := by decide +kernel
theorem eval_52_3 : (allT fun l => twoPlates red blue blue red grey red grey l) = true := by decide +kernel
theorem eval_52_4 : (allT fun l => twoPlates red blue blue red grey red red l) = true := by decide +kernel
theorem eval_52_5 : (allT fun l => twoPlates red blue blue red grey red blue l) = true := by decide +kernel
theorem eval_52_6 : (allT fun l => twoPlates red blue blue red grey blue grey l) = true := by decide +kernel
theorem eval_52_7 : (allT fun l => twoPlates red blue blue red grey blue red l) = true := by decide +kernel
theorem eval_52_8 : (allT fun l => twoPlates red blue blue red grey blue blue l) = true := by decide +kernel
theorem eval_52_9 : (allT fun l => twoPlates red blue blue red red grey grey l) = true := by decide +kernel
theorem eval_52_10 : (allT fun l => twoPlates red blue blue red red grey red l) = true := by decide +kernel
theorem eval_52_11 : (allT fun l => twoPlates red blue blue red red grey blue l) = true := by decide +kernel
theorem eval_52_12 : (allT fun l => twoPlates red blue blue red red red grey l) = true := by decide +kernel
theorem eval_52_13 : (allT fun l => twoPlates red blue blue red red red red l) = true := by decide +kernel
theorem eval_52_14 : (allT fun l => twoPlates red blue blue red red red blue l) = true := by decide +kernel
theorem eval_52_15 : (allT fun l => twoPlates red blue blue red red blue grey l) = true := by decide +kernel
theorem eval_52_16 : (allT fun l => twoPlates red blue blue red red blue red l) = true := by decide +kernel
theorem eval_52_17 : (allT fun l => twoPlates red blue blue red red blue blue l) = true := by decide +kernel
theorem eval_52_18 : (allT fun l => twoPlates red blue blue red blue grey grey l) = true := by decide +kernel
theorem eval_52_19 : (allT fun l => twoPlates red blue blue red blue grey red l) = true := by decide +kernel
theorem eval_52_20 : (allT fun l => twoPlates red blue blue red blue grey blue l) = true := by decide +kernel
theorem eval_52_21 : (allT fun l => twoPlates red blue blue red blue red grey l) = true := by decide +kernel
theorem eval_52_22 : (allT fun l => twoPlates red blue blue red blue red red l) = true := by decide +kernel
theorem eval_52_23 : (allT fun l => twoPlates red blue blue red blue red blue l) = true := by decide +kernel
theorem eval_52_24 : (allT fun l => twoPlates red blue blue red blue blue grey l) = true := by decide +kernel
theorem eval_52_25 : (allT fun l => twoPlates red blue blue red blue blue red l) = true := by decide +kernel
theorem eval_52_26 : (allT fun l => twoPlates red blue blue red blue blue blue l) = true := by decide +kernel

theorem batch52 : batch red blue blue red = true := by
  apply join_colours
  intro i j k l
  cases i <;> cases j <;> cases k
  · exact getT eval_52_0 l
  · exact getT eval_52_1 l
  · exact getT eval_52_2 l
  · exact getT eval_52_3 l
  · exact getT eval_52_4 l
  · exact getT eval_52_5 l
  · exact getT eval_52_6 l
  · exact getT eval_52_7 l
  · exact getT eval_52_8 l
  · exact getT eval_52_9 l
  · exact getT eval_52_10 l
  · exact getT eval_52_11 l
  · exact getT eval_52_12 l
  · exact getT eval_52_13 l
  · exact getT eval_52_14 l
  · exact getT eval_52_15 l
  · exact getT eval_52_16 l
  · exact getT eval_52_17 l
  · exact getT eval_52_18 l
  · exact getT eval_52_19 l
  · exact getT eval_52_20 l
  · exact getT eval_52_21 l
  · exact getT eval_52_22 l
  · exact getT eval_52_23 l
  · exact getT eval_52_24 l
  · exact getT eval_52_25 l
  · exact getT eval_52_26 l

theorem eval_53_0 : (twoPlates red blue blue blue grey grey grey grey) = true := by decide +kernel
theorem eval_53_1 : (twoPlates red blue blue blue grey grey grey red) = true := by decide +kernel
theorem eval_53_2 : (twoPlates red blue blue blue grey grey grey blue) = true := by decide +kernel
theorem eval_53_3 : (twoPlates red blue blue blue grey grey red grey) = true := by decide +kernel
theorem eval_53_4 : (twoPlates red blue blue blue grey grey red red) = true := by decide +kernel
theorem eval_53_5 : (twoPlates red blue blue blue grey grey red blue) = true := by decide +kernel
theorem eval_53_6 : (twoPlates red blue blue blue grey grey blue grey) = true := by decide +kernel
theorem eval_53_7 : (twoPlates red blue blue blue grey grey blue red) = true := by decide +kernel
theorem eval_53_8 : (twoPlates red blue blue blue grey grey blue blue) = true := by decide +kernel
theorem eval_53_9 : (twoPlates red blue blue blue grey red grey grey) = true := by decide +kernel
theorem eval_53_10 : (twoPlates red blue blue blue grey red grey red) = true := by decide +kernel
theorem eval_53_11 : (twoPlates red blue blue blue grey red grey blue) = true := by decide +kernel
theorem eval_53_12 : (twoPlates red blue blue blue grey red red grey) = true := by decide +kernel
theorem eval_53_13 : (twoPlates red blue blue blue grey red red red) = true := by decide +kernel
theorem eval_53_14 : (twoPlates red blue blue blue grey red red blue) = true := by decide +kernel
theorem eval_53_15 : (twoPlates red blue blue blue grey red blue grey) = true := by decide +kernel
theorem eval_53_16 : (twoPlates red blue blue blue grey red blue red) = true := by decide +kernel
theorem eval_53_17 : (twoPlates red blue blue blue grey red blue blue) = true := by decide +kernel
theorem eval_53_18 : (twoPlates red blue blue blue grey blue grey grey) = true := by decide +kernel
theorem eval_53_19 : (twoPlates red blue blue blue grey blue grey red) = true := by decide +kernel
theorem eval_53_20 : (twoPlates red blue blue blue grey blue grey blue) = true := by decide +kernel
theorem eval_53_21 : (twoPlates red blue blue blue grey blue red grey) = true := by decide +kernel
theorem eval_53_22 : (twoPlates red blue blue blue grey blue red red) = true := by decide +kernel
theorem eval_53_23 : (twoPlates red blue blue blue grey blue red blue) = true := by decide +kernel
theorem eval_53_24 : (twoPlates red blue blue blue grey blue blue grey) = true := by decide +kernel
theorem eval_53_25 : (twoPlates red blue blue blue grey blue blue red) = true := by decide +kernel
theorem eval_53_26 : (twoPlates red blue blue blue grey blue blue blue) = true := by decide +kernel
theorem eval_53_27 : (twoPlates red blue blue blue red grey grey grey) = true := by decide +kernel
theorem eval_53_28 : (twoPlates red blue blue blue red grey grey red) = true := by decide +kernel
theorem eval_53_29 : (twoPlates red blue blue blue red grey grey blue) = true := by decide +kernel
theorem eval_53_30 : (twoPlates red blue blue blue red grey red grey) = true := by decide +kernel
theorem eval_53_31 : (twoPlates red blue blue blue red grey red red) = true := by decide +kernel
theorem eval_53_32 : (twoPlates red blue blue blue red grey red blue) = true := by decide +kernel
theorem eval_53_33 : (twoPlates red blue blue blue red grey blue grey) = true := by decide +kernel
theorem eval_53_34 : (twoPlates red blue blue blue red grey blue red) = true := by decide +kernel
theorem eval_53_35 : (twoPlates red blue blue blue red grey blue blue) = true := by decide +kernel
theorem eval_53_36 : (twoPlates red blue blue blue red red grey grey) = true := by decide +kernel
theorem eval_53_37 : (twoPlates red blue blue blue red red grey red) = true := by decide +kernel
theorem eval_53_38 : (twoPlates red blue blue blue red red grey blue) = true := by decide +kernel
theorem eval_53_39 : (twoPlates red blue blue blue red red red grey) = true := by decide +kernel
theorem eval_53_40 : (twoPlates red blue blue blue red red red red) = true := by decide +kernel
theorem eval_53_41 : (twoPlates red blue blue blue red red red blue) = true := by decide +kernel
theorem eval_53_42 : (twoPlates red blue blue blue red red blue grey) = true := by decide +kernel
theorem eval_53_43 : (twoPlates red blue blue blue red red blue red) = true := by decide +kernel
theorem eval_53_44 : (twoPlates red blue blue blue red red blue blue) = true := by decide +kernel
theorem eval_53_45 : (twoPlates red blue blue blue red blue grey grey) = true := by decide +kernel
theorem eval_53_46 : (twoPlates red blue blue blue red blue grey red) = true := by decide +kernel
theorem eval_53_47 : (twoPlates red blue blue blue red blue grey blue) = true := by decide +kernel
theorem eval_53_48 : (twoPlates red blue blue blue red blue red grey) = true := by decide +kernel
theorem eval_53_49 : (twoPlates red blue blue blue red blue red red) = true := by decide +kernel
theorem eval_53_50 : (twoPlates red blue blue blue red blue red blue) = true := by decide +kernel
theorem eval_53_51 : (twoPlates red blue blue blue red blue blue grey) = true := by decide +kernel
theorem eval_53_52 : (twoPlates red blue blue blue red blue blue red) = true := by decide +kernel
theorem eval_53_53 : (twoPlates red blue blue blue red blue blue blue) = true := by decide +kernel
theorem eval_53_54 : (twoPlates red blue blue blue blue grey grey grey) = true := by decide +kernel
theorem eval_53_55 : (twoPlates red blue blue blue blue grey grey red) = true := by decide +kernel
theorem eval_53_56 : (twoPlates red blue blue blue blue grey grey blue) = true := by decide +kernel
theorem eval_53_57 : (twoPlates red blue blue blue blue grey red grey) = true := by decide +kernel
theorem eval_53_58 : (twoPlates red blue blue blue blue grey red red) = true := by decide +kernel
theorem eval_53_59 : (twoPlates red blue blue blue blue grey red blue) = true := by decide +kernel
theorem eval_53_60 : (twoPlates red blue blue blue blue grey blue grey) = true := by decide +kernel
theorem eval_53_61 : (twoPlates red blue blue blue blue grey blue red) = true := by decide +kernel
theorem eval_53_62 : (twoPlates red blue blue blue blue grey blue blue) = true := by decide +kernel
theorem eval_53_63 : (twoPlates red blue blue blue blue red grey grey) = true := by decide +kernel
theorem eval_53_64 : (twoPlates red blue blue blue blue red grey red) = true := by decide +kernel
theorem eval_53_65 : (twoPlates red blue blue blue blue red grey blue) = true := by decide +kernel
theorem eval_53_66 : (twoPlates red blue blue blue blue red red grey) = true := by decide +kernel
theorem eval_53_67 : (twoPlates red blue blue blue blue red red red) = true := by decide +kernel
theorem eval_53_68 : (twoPlates red blue blue blue blue red red blue) = true := by decide +kernel
theorem eval_53_69 : (twoPlates red blue blue blue blue red blue grey) = true := by decide +kernel
theorem eval_53_70 : (twoPlates red blue blue blue blue red blue red) = true := by decide +kernel
theorem eval_53_71 : (twoPlates red blue blue blue blue red blue blue) = true := by decide +kernel
theorem eval_53_72 : (twoPlates red blue blue blue blue blue grey grey) = true := by decide +kernel
theorem eval_53_73 : (twoPlates red blue blue blue blue blue grey red) = true := by decide +kernel
theorem eval_53_74 : (twoPlates red blue blue blue blue blue grey blue) = true := by decide +kernel
theorem eval_53_75 : (twoPlates red blue blue blue blue blue red grey) = true := by decide +kernel
theorem eval_53_76 : (twoPlates red blue blue blue blue blue red red) = true := by decide +kernel
theorem eval_53_77 : (twoPlates red blue blue blue blue blue red blue) = true := by decide +kernel
theorem eval_53_78 : (twoPlates red blue blue blue blue blue blue grey) = true := by decide +kernel
theorem eval_53_79 : (twoPlates red blue blue blue blue blue blue red) = true := by decide +kernel
theorem eval_53_80 : (twoPlates red blue blue blue blue blue blue blue) = true := by decide +kernel

theorem batch53 : batch red blue blue blue = true := by
  apply join_colours
  intro i j k l
  cases i <;> cases j <;> cases k <;> cases l
  · exact eval_53_0
  · exact eval_53_1
  · exact eval_53_2
  · exact eval_53_3
  · exact eval_53_4
  · exact eval_53_5
  · exact eval_53_6
  · exact eval_53_7
  · exact eval_53_8
  · exact eval_53_9
  · exact eval_53_10
  · exact eval_53_11
  · exact eval_53_12
  · exact eval_53_13
  · exact eval_53_14
  · exact eval_53_15
  · exact eval_53_16
  · exact eval_53_17
  · exact eval_53_18
  · exact eval_53_19
  · exact eval_53_20
  · exact eval_53_21
  · exact eval_53_22
  · exact eval_53_23
  · exact eval_53_24
  · exact eval_53_25
  · exact eval_53_26
  · exact eval_53_27
  · exact eval_53_28
  · exact eval_53_29
  · exact eval_53_30
  · exact eval_53_31
  · exact eval_53_32
  · exact eval_53_33
  · exact eval_53_34
  · exact eval_53_35
  · exact eval_53_36
  · exact eval_53_37
  · exact eval_53_38
  · exact eval_53_39
  · exact eval_53_40
  · exact eval_53_41
  · exact eval_53_42
  · exact eval_53_43
  · exact eval_53_44
  · exact eval_53_45
  · exact eval_53_46
  · exact eval_53_47
  · exact eval_53_48
  · exact eval_53_49
  · exact eval_53_50
  · exact eval_53_51
  · exact eval_53_52
  · exact eval_53_53
  · exact eval_53_54
  · exact eval_53_55
  · exact eval_53_56
  · exact eval_53_57
  · exact eval_53_58
  · exact eval_53_59
  · exact eval_53_60
  · exact eval_53_61
  · exact eval_53_62
  · exact eval_53_63
  · exact eval_53_64
  · exact eval_53_65
  · exact eval_53_66
  · exact eval_53_67
  · exact eval_53_68
  · exact eval_53_69
  · exact eval_53_70
  · exact eval_53_71
  · exact eval_53_72
  · exact eval_53_73
  · exact eval_53_74
  · exact eval_53_75
  · exact eval_53_76
  · exact eval_53_77
  · exact eval_53_78
  · exact eval_53_79
  · exact eval_53_80

theorem batch54 : batch blue grey grey grey = true := by decide +kernel
theorem batch55 : batch blue grey grey red = true := by decide +kernel
theorem eval_56_0 : (allT fun k => allT fun l => twoPlates blue grey grey blue grey grey k l) = true := by decide +kernel
theorem eval_56_1 : (allT fun k => allT fun l => twoPlates blue grey grey blue grey red k l) = true := by decide +kernel
theorem eval_56_2 : (allT fun k => allT fun l => twoPlates blue grey grey blue grey blue k l) = true := by decide +kernel
theorem eval_56_3 : (allT fun k => allT fun l => twoPlates blue grey grey blue red grey k l) = true := by decide +kernel
theorem eval_56_4 : (allT fun k => allT fun l => twoPlates blue grey grey blue red red k l) = true := by decide +kernel
theorem eval_56_5 : (allT fun k => allT fun l => twoPlates blue grey grey blue red blue k l) = true := by decide +kernel
theorem eval_56_6 : (allT fun k => allT fun l => twoPlates blue grey grey blue blue grey k l) = true := by decide +kernel
theorem eval_56_7 : (allT fun k => allT fun l => twoPlates blue grey grey blue blue red k l) = true := by decide +kernel
theorem eval_56_8 : (allT fun k => allT fun l => twoPlates blue grey grey blue blue blue k l) = true := by decide +kernel

theorem batch56 : batch blue grey grey blue = true := by
  apply join_colours
  intro i j k l
  cases i <;> cases j
  · exact getT (getT eval_56_0 k) l
  · exact getT (getT eval_56_1 k) l
  · exact getT (getT eval_56_2 k) l
  · exact getT (getT eval_56_3 k) l
  · exact getT (getT eval_56_4 k) l
  · exact getT (getT eval_56_5 k) l
  · exact getT (getT eval_56_6 k) l
  · exact getT (getT eval_56_7 k) l
  · exact getT (getT eval_56_8 k) l

theorem batch57 : batch blue grey red grey = true := by decide +kernel
theorem batch58 : batch blue grey red red = true := by decide +kernel
theorem eval_59_0 : (allT fun k => allT fun l => twoPlates blue grey red blue grey grey k l) = true := by decide +kernel
theorem eval_59_1 : (allT fun k => allT fun l => twoPlates blue grey red blue grey red k l) = true := by decide +kernel
theorem eval_59_2 : (allT fun k => allT fun l => twoPlates blue grey red blue grey blue k l) = true := by decide +kernel
theorem eval_59_3 : (allT fun k => allT fun l => twoPlates blue grey red blue red grey k l) = true := by decide +kernel
theorem eval_59_4 : (allT fun k => allT fun l => twoPlates blue grey red blue red red k l) = true := by decide +kernel
theorem eval_59_5 : (allT fun k => allT fun l => twoPlates blue grey red blue red blue k l) = true := by decide +kernel
theorem eval_59_6 : (allT fun k => allT fun l => twoPlates blue grey red blue blue grey k l) = true := by decide +kernel
theorem eval_59_7 : (allT fun k => allT fun l => twoPlates blue grey red blue blue red k l) = true := by decide +kernel
theorem eval_59_8 : (allT fun k => allT fun l => twoPlates blue grey red blue blue blue k l) = true := by decide +kernel

theorem batch59 : batch blue grey red blue = true := by
  apply join_colours
  intro i j k l
  cases i <;> cases j
  · exact getT (getT eval_59_0 k) l
  · exact getT (getT eval_59_1 k) l
  · exact getT (getT eval_59_2 k) l
  · exact getT (getT eval_59_3 k) l
  · exact getT (getT eval_59_4 k) l
  · exact getT (getT eval_59_5 k) l
  · exact getT (getT eval_59_6 k) l
  · exact getT (getT eval_59_7 k) l
  · exact getT (getT eval_59_8 k) l

theorem batch60 : batch blue grey blue grey = true := by decide +kernel
theorem eval_61_0 : (allT fun l => twoPlates blue grey blue red grey grey grey l) = true := by decide +kernel
theorem eval_61_1 : (allT fun l => twoPlates blue grey blue red grey grey red l) = true := by decide +kernel
theorem eval_61_2 : (allT fun l => twoPlates blue grey blue red grey grey blue l) = true := by decide +kernel
theorem eval_61_3 : (allT fun l => twoPlates blue grey blue red grey red grey l) = true := by decide +kernel
theorem eval_61_4 : (allT fun l => twoPlates blue grey blue red grey red red l) = true := by decide +kernel
theorem eval_61_5 : (allT fun l => twoPlates blue grey blue red grey red blue l) = true := by decide +kernel
theorem eval_61_6 : (allT fun l => twoPlates blue grey blue red grey blue grey l) = true := by decide +kernel
theorem eval_61_7 : (allT fun l => twoPlates blue grey blue red grey blue red l) = true := by decide +kernel
theorem eval_61_8 : (allT fun l => twoPlates blue grey blue red grey blue blue l) = true := by decide +kernel
theorem eval_61_9 : (allT fun l => twoPlates blue grey blue red red grey grey l) = true := by decide +kernel
theorem eval_61_10 : (allT fun l => twoPlates blue grey blue red red grey red l) = true := by decide +kernel
theorem eval_61_11 : (allT fun l => twoPlates blue grey blue red red grey blue l) = true := by decide +kernel
theorem eval_61_12 : (allT fun l => twoPlates blue grey blue red red red grey l) = true := by decide +kernel
theorem eval_61_13 : (allT fun l => twoPlates blue grey blue red red red red l) = true := by decide +kernel
theorem eval_61_14 : (allT fun l => twoPlates blue grey blue red red red blue l) = true := by decide +kernel
theorem eval_61_15 : (allT fun l => twoPlates blue grey blue red red blue grey l) = true := by decide +kernel
theorem eval_61_16 : (allT fun l => twoPlates blue grey blue red red blue red l) = true := by decide +kernel
theorem eval_61_17 : (allT fun l => twoPlates blue grey blue red red blue blue l) = true := by decide +kernel
theorem eval_61_18 : (allT fun l => twoPlates blue grey blue red blue grey grey l) = true := by decide +kernel
theorem eval_61_19 : (allT fun l => twoPlates blue grey blue red blue grey red l) = true := by decide +kernel
theorem eval_61_20 : (allT fun l => twoPlates blue grey blue red blue grey blue l) = true := by decide +kernel
theorem eval_61_21 : (allT fun l => twoPlates blue grey blue red blue red grey l) = true := by decide +kernel
theorem eval_61_22 : (allT fun l => twoPlates blue grey blue red blue red red l) = true := by decide +kernel
theorem eval_61_23 : (allT fun l => twoPlates blue grey blue red blue red blue l) = true := by decide +kernel
theorem eval_61_24 : (allT fun l => twoPlates blue grey blue red blue blue grey l) = true := by decide +kernel
theorem eval_61_25 : (allT fun l => twoPlates blue grey blue red blue blue red l) = true := by decide +kernel
theorem eval_61_26 : (allT fun l => twoPlates blue grey blue red blue blue blue l) = true := by decide +kernel

theorem batch61 : batch blue grey blue red = true := by
  apply join_colours
  intro i j k l
  cases i <;> cases j <;> cases k
  · exact getT eval_61_0 l
  · exact getT eval_61_1 l
  · exact getT eval_61_2 l
  · exact getT eval_61_3 l
  · exact getT eval_61_4 l
  · exact getT eval_61_5 l
  · exact getT eval_61_6 l
  · exact getT eval_61_7 l
  · exact getT eval_61_8 l
  · exact getT eval_61_9 l
  · exact getT eval_61_10 l
  · exact getT eval_61_11 l
  · exact getT eval_61_12 l
  · exact getT eval_61_13 l
  · exact getT eval_61_14 l
  · exact getT eval_61_15 l
  · exact getT eval_61_16 l
  · exact getT eval_61_17 l
  · exact getT eval_61_18 l
  · exact getT eval_61_19 l
  · exact getT eval_61_20 l
  · exact getT eval_61_21 l
  · exact getT eval_61_22 l
  · exact getT eval_61_23 l
  · exact getT eval_61_24 l
  · exact getT eval_61_25 l
  · exact getT eval_61_26 l

theorem eval_62_0 : (allT fun l => twoPlates blue grey blue blue grey grey grey l) = true := by decide +kernel
theorem eval_62_1 : (allT fun l => twoPlates blue grey blue blue grey grey red l) = true := by decide +kernel
theorem eval_62_2 : (allT fun l => twoPlates blue grey blue blue grey grey blue l) = true := by decide +kernel
theorem eval_62_3 : (allT fun l => twoPlates blue grey blue blue grey red grey l) = true := by decide +kernel
theorem eval_62_4 : (allT fun l => twoPlates blue grey blue blue grey red red l) = true := by decide +kernel
theorem eval_62_5 : (allT fun l => twoPlates blue grey blue blue grey red blue l) = true := by decide +kernel
theorem eval_62_6 : (allT fun l => twoPlates blue grey blue blue grey blue grey l) = true := by decide +kernel
theorem eval_62_7 : (allT fun l => twoPlates blue grey blue blue grey blue red l) = true := by decide +kernel
theorem eval_62_8 : (allT fun l => twoPlates blue grey blue blue grey blue blue l) = true := by decide +kernel
theorem eval_62_9 : (allT fun l => twoPlates blue grey blue blue red grey grey l) = true := by decide +kernel
theorem eval_62_10 : (allT fun l => twoPlates blue grey blue blue red grey red l) = true := by decide +kernel
theorem eval_62_11 : (allT fun l => twoPlates blue grey blue blue red grey blue l) = true := by decide +kernel
theorem eval_62_12 : (allT fun l => twoPlates blue grey blue blue red red grey l) = true := by decide +kernel
theorem eval_62_13 : (allT fun l => twoPlates blue grey blue blue red red red l) = true := by decide +kernel
theorem eval_62_14 : (allT fun l => twoPlates blue grey blue blue red red blue l) = true := by decide +kernel
theorem eval_62_15 : (allT fun l => twoPlates blue grey blue blue red blue grey l) = true := by decide +kernel
theorem eval_62_16 : (allT fun l => twoPlates blue grey blue blue red blue red l) = true := by decide +kernel
theorem eval_62_17 : (allT fun l => twoPlates blue grey blue blue red blue blue l) = true := by decide +kernel
theorem eval_62_18 : (allT fun l => twoPlates blue grey blue blue blue grey grey l) = true := by decide +kernel
theorem eval_62_19 : (allT fun l => twoPlates blue grey blue blue blue grey red l) = true := by decide +kernel
theorem eval_62_20 : (allT fun l => twoPlates blue grey blue blue blue grey blue l) = true := by decide +kernel
theorem eval_62_21 : (allT fun l => twoPlates blue grey blue blue blue red grey l) = true := by decide +kernel
theorem eval_62_22 : (allT fun l => twoPlates blue grey blue blue blue red red l) = true := by decide +kernel
theorem eval_62_23 : (allT fun l => twoPlates blue grey blue blue blue red blue l) = true := by decide +kernel
theorem eval_62_24 : (allT fun l => twoPlates blue grey blue blue blue blue grey l) = true := by decide +kernel
theorem eval_62_25 : (allT fun l => twoPlates blue grey blue blue blue blue red l) = true := by decide +kernel
theorem eval_62_26 : (allT fun l => twoPlates blue grey blue blue blue blue blue l) = true := by decide +kernel

theorem batch62 : batch blue grey blue blue = true := by
  apply join_colours
  intro i j k l
  cases i <;> cases j <;> cases k
  · exact getT eval_62_0 l
  · exact getT eval_62_1 l
  · exact getT eval_62_2 l
  · exact getT eval_62_3 l
  · exact getT eval_62_4 l
  · exact getT eval_62_5 l
  · exact getT eval_62_6 l
  · exact getT eval_62_7 l
  · exact getT eval_62_8 l
  · exact getT eval_62_9 l
  · exact getT eval_62_10 l
  · exact getT eval_62_11 l
  · exact getT eval_62_12 l
  · exact getT eval_62_13 l
  · exact getT eval_62_14 l
  · exact getT eval_62_15 l
  · exact getT eval_62_16 l
  · exact getT eval_62_17 l
  · exact getT eval_62_18 l
  · exact getT eval_62_19 l
  · exact getT eval_62_20 l
  · exact getT eval_62_21 l
  · exact getT eval_62_22 l
  · exact getT eval_62_23 l
  · exact getT eval_62_24 l
  · exact getT eval_62_25 l
  · exact getT eval_62_26 l

theorem batch63 : batch blue red grey grey = true := by decide +kernel
theorem batch64 : batch blue red grey red = true := by decide +kernel
theorem batch65 : batch blue red grey blue = true := by decide +kernel
theorem batch66 : batch blue red red grey = true := by decide +kernel
theorem batch67 : batch blue red red red = true := by decide +kernel
theorem eval_68_0 : (twoPlates blue red red blue grey grey grey grey) = true := by decide +kernel
theorem eval_68_1 : (twoPlates blue red red blue grey grey grey red) = true := by decide +kernel
theorem eval_68_2 : (twoPlates blue red red blue grey grey grey blue) = true := by decide +kernel
theorem eval_68_3 : (twoPlates blue red red blue grey grey red grey) = true := by decide +kernel
theorem eval_68_4 : (twoPlates blue red red blue grey grey red red) = true := by decide +kernel
theorem eval_68_5 : (twoPlates blue red red blue grey grey red blue) = true := by decide +kernel
theorem eval_68_6 : (twoPlates blue red red blue grey grey blue grey) = true := by decide +kernel
theorem eval_68_7 : (twoPlates blue red red blue grey grey blue red) = true := by decide +kernel
theorem eval_68_8 : (twoPlates blue red red blue grey grey blue blue) = true := by decide +kernel
theorem eval_68_9 : (twoPlates blue red red blue grey red grey grey) = true := by decide +kernel
theorem eval_68_10 : (twoPlates blue red red blue grey red grey red) = true := by decide +kernel
theorem eval_68_11 : (twoPlates blue red red blue grey red grey blue) = true := by decide +kernel
theorem eval_68_12 : (twoPlates blue red red blue grey red red grey) = true := by decide +kernel
theorem eval_68_13 : (twoPlates blue red red blue grey red red red) = true := by decide +kernel
theorem eval_68_14 : (twoPlates blue red red blue grey red red blue) = true := by decide +kernel
theorem eval_68_15 : (twoPlates blue red red blue grey red blue grey) = true := by decide +kernel
theorem eval_68_16 : (twoPlates blue red red blue grey red blue red) = true := by decide +kernel
theorem eval_68_17 : (twoPlates blue red red blue grey red blue blue) = true := by decide +kernel
theorem eval_68_18 : (twoPlates blue red red blue grey blue grey grey) = true := by decide +kernel
theorem eval_68_19 : (twoPlates blue red red blue grey blue grey red) = true := by decide +kernel
theorem eval_68_20 : (twoPlates blue red red blue grey blue grey blue) = true := by decide +kernel
theorem eval_68_21 : (twoPlates blue red red blue grey blue red grey) = true := by decide +kernel
theorem eval_68_22 : (twoPlates blue red red blue grey blue red red) = true := by decide +kernel
theorem eval_68_23 : (twoPlates blue red red blue grey blue red blue) = true := by decide +kernel
theorem eval_68_24 : (twoPlates blue red red blue grey blue blue grey) = true := by decide +kernel
theorem eval_68_25 : (twoPlates blue red red blue grey blue blue red) = true := by decide +kernel
theorem eval_68_26 : (twoPlates blue red red blue grey blue blue blue) = true := by decide +kernel
theorem eval_68_27 : (twoPlates blue red red blue red grey grey grey) = true := by decide +kernel
theorem eval_68_28 : (twoPlates blue red red blue red grey grey red) = true := by decide +kernel
theorem eval_68_29 : (twoPlates blue red red blue red grey grey blue) = true := by decide +kernel
theorem eval_68_30 : (twoPlates blue red red blue red grey red grey) = true := by decide +kernel
theorem eval_68_31 : (twoPlates blue red red blue red grey red red) = true := by decide +kernel
theorem eval_68_32 : (twoPlates blue red red blue red grey red blue) = true := by decide +kernel
theorem eval_68_33 : (twoPlates blue red red blue red grey blue grey) = true := by decide +kernel
theorem eval_68_34 : (twoPlates blue red red blue red grey blue red) = true := by decide +kernel
theorem eval_68_35 : (twoPlates blue red red blue red grey blue blue) = true := by decide +kernel
theorem eval_68_36 : (twoPlates blue red red blue red red grey grey) = true := by decide +kernel
theorem eval_68_37 : (twoPlates blue red red blue red red grey red) = true := by decide +kernel
theorem eval_68_38 : (twoPlates blue red red blue red red grey blue) = true := by decide +kernel
theorem eval_68_39 : (twoPlates blue red red blue red red red grey) = true := by decide +kernel
theorem eval_68_40 : (twoPlates blue red red blue red red red red) = true := by decide +kernel
theorem eval_68_41 : (twoPlates blue red red blue red red red blue) = true := by decide +kernel
theorem eval_68_42 : (twoPlates blue red red blue red red blue grey) = true := by decide +kernel
theorem eval_68_43 : (twoPlates blue red red blue red red blue red) = true := by decide +kernel
theorem eval_68_44 : (twoPlates blue red red blue red red blue blue) = true := by decide +kernel
theorem eval_68_45 : (twoPlates blue red red blue red blue grey grey) = true := by decide +kernel
theorem eval_68_46 : (twoPlates blue red red blue red blue grey red) = true := by decide +kernel
theorem eval_68_47 : (twoPlates blue red red blue red blue grey blue) = true := by decide +kernel
theorem eval_68_48 : (twoPlates blue red red blue red blue red grey) = true := by decide +kernel
theorem eval_68_49 : (twoPlates blue red red blue red blue red red) = true := by decide +kernel
theorem eval_68_50 : (twoPlates blue red red blue red blue red blue) = true := by decide +kernel
theorem eval_68_51 : (twoPlates blue red red blue red blue blue grey) = true := by decide +kernel
theorem eval_68_52 : (twoPlates blue red red blue red blue blue red) = true := by decide +kernel
theorem eval_68_53 : (twoPlates blue red red blue red blue blue blue) = true := by decide +kernel
theorem eval_68_54 : (twoPlates blue red red blue blue grey grey grey) = true := by decide +kernel
theorem eval_68_55 : (twoPlates blue red red blue blue grey grey red) = true := by decide +kernel
theorem eval_68_56 : (twoPlates blue red red blue blue grey grey blue) = true := by decide +kernel
theorem eval_68_57 : (twoPlates blue red red blue blue grey red grey) = true := by decide +kernel
theorem eval_68_58 : (twoPlates blue red red blue blue grey red red) = true := by decide +kernel
theorem eval_68_59 : (twoPlates blue red red blue blue grey red blue) = true := by decide +kernel
theorem eval_68_60 : (twoPlates blue red red blue blue grey blue grey) = true := by decide +kernel
theorem eval_68_61 : (twoPlates blue red red blue blue grey blue red) = true := by decide +kernel
theorem eval_68_62 : (twoPlates blue red red blue blue grey blue blue) = true := by decide +kernel
theorem eval_68_63 : (twoPlates blue red red blue blue red grey grey) = true := by decide +kernel
theorem eval_68_64 : (twoPlates blue red red blue blue red grey red) = true := by decide +kernel
theorem eval_68_65 : (twoPlates blue red red blue blue red grey blue) = true := by decide +kernel
theorem eval_68_66 : (twoPlates blue red red blue blue red red grey) = true := by decide +kernel
theorem eval_68_67 : (twoPlates blue red red blue blue red red red) = true := by decide +kernel
theorem eval_68_68 : (twoPlates blue red red blue blue red red blue) = true := by decide +kernel
theorem eval_68_69 : (twoPlates blue red red blue blue red blue grey) = true := by decide +kernel
theorem eval_68_70 : (twoPlates blue red red blue blue red blue red) = true := by decide +kernel
theorem eval_68_71 : (twoPlates blue red red blue blue red blue blue) = true := by decide +kernel
theorem eval_68_72 : (twoPlates blue red red blue blue blue grey grey) = true := by decide +kernel
theorem eval_68_73 : (twoPlates blue red red blue blue blue grey red) = true := by decide +kernel
theorem eval_68_74 : (twoPlates blue red red blue blue blue grey blue) = true := by decide +kernel
theorem eval_68_75 : (twoPlates blue red red blue blue blue red grey) = true := by decide +kernel
theorem eval_68_76 : (twoPlates blue red red blue blue blue red red) = true := by decide +kernel
theorem eval_68_77 : (twoPlates blue red red blue blue blue red blue) = true := by decide +kernel
theorem eval_68_78 : (twoPlates blue red red blue blue blue blue grey) = true := by decide +kernel
theorem eval_68_79 : (twoPlates blue red red blue blue blue blue red) = true := by decide +kernel
theorem eval_68_80 : (twoPlates blue red red blue blue blue blue blue) = true := by decide +kernel

theorem batch68 : batch blue red red blue = true := by
  apply join_colours
  intro i j k l
  cases i <;> cases j <;> cases k <;> cases l
  · exact eval_68_0
  · exact eval_68_1
  · exact eval_68_2
  · exact eval_68_3
  · exact eval_68_4
  · exact eval_68_5
  · exact eval_68_6
  · exact eval_68_7
  · exact eval_68_8
  · exact eval_68_9
  · exact eval_68_10
  · exact eval_68_11
  · exact eval_68_12
  · exact eval_68_13
  · exact eval_68_14
  · exact eval_68_15
  · exact eval_68_16
  · exact eval_68_17
  · exact eval_68_18
  · exact eval_68_19
  · exact eval_68_20
  · exact eval_68_21
  · exact eval_68_22
  · exact eval_68_23
  · exact eval_68_24
  · exact eval_68_25
  · exact eval_68_26
  · exact eval_68_27
  · exact eval_68_28
  · exact eval_68_29
  · exact eval_68_30
  · exact eval_68_31
  · exact eval_68_32
  · exact eval_68_33
  · exact eval_68_34
  · exact eval_68_35
  · exact eval_68_36
  · exact eval_68_37
  · exact eval_68_38
  · exact eval_68_39
  · exact eval_68_40
  · exact eval_68_41
  · exact eval_68_42
  · exact eval_68_43
  · exact eval_68_44
  · exact eval_68_45
  · exact eval_68_46
  · exact eval_68_47
  · exact eval_68_48
  · exact eval_68_49
  · exact eval_68_50
  · exact eval_68_51
  · exact eval_68_52
  · exact eval_68_53
  · exact eval_68_54
  · exact eval_68_55
  · exact eval_68_56
  · exact eval_68_57
  · exact eval_68_58
  · exact eval_68_59
  · exact eval_68_60
  · exact eval_68_61
  · exact eval_68_62
  · exact eval_68_63
  · exact eval_68_64
  · exact eval_68_65
  · exact eval_68_66
  · exact eval_68_67
  · exact eval_68_68
  · exact eval_68_69
  · exact eval_68_70
  · exact eval_68_71
  · exact eval_68_72
  · exact eval_68_73
  · exact eval_68_74
  · exact eval_68_75
  · exact eval_68_76
  · exact eval_68_77
  · exact eval_68_78
  · exact eval_68_79
  · exact eval_68_80

theorem batch69 : batch blue red blue grey = true := by decide +kernel
theorem eval_70_0 : (allT fun l => twoPlates blue red blue red grey grey grey l) = true := by decide +kernel
theorem eval_70_1 : (allT fun l => twoPlates blue red blue red grey grey red l) = true := by decide +kernel
theorem eval_70_2 : (allT fun l => twoPlates blue red blue red grey grey blue l) = true := by decide +kernel
theorem eval_70_3 : (allT fun l => twoPlates blue red blue red grey red grey l) = true := by decide +kernel
theorem eval_70_4 : (allT fun l => twoPlates blue red blue red grey red red l) = true := by decide +kernel
theorem eval_70_5 : (allT fun l => twoPlates blue red blue red grey red blue l) = true := by decide +kernel
theorem eval_70_6 : (allT fun l => twoPlates blue red blue red grey blue grey l) = true := by decide +kernel
theorem eval_70_7 : (allT fun l => twoPlates blue red blue red grey blue red l) = true := by decide +kernel
theorem eval_70_8 : (allT fun l => twoPlates blue red blue red grey blue blue l) = true := by decide +kernel
theorem eval_70_9 : (allT fun l => twoPlates blue red blue red red grey grey l) = true := by decide +kernel
theorem eval_70_10 : (allT fun l => twoPlates blue red blue red red grey red l) = true := by decide +kernel
theorem eval_70_11 : (allT fun l => twoPlates blue red blue red red grey blue l) = true := by decide +kernel
theorem eval_70_12 : (allT fun l => twoPlates blue red blue red red red grey l) = true := by decide +kernel
theorem eval_70_13 : (allT fun l => twoPlates blue red blue red red red red l) = true := by decide +kernel
theorem eval_70_14 : (allT fun l => twoPlates blue red blue red red red blue l) = true := by decide +kernel
theorem eval_70_15 : (allT fun l => twoPlates blue red blue red red blue grey l) = true := by decide +kernel
theorem eval_70_16 : (allT fun l => twoPlates blue red blue red red blue red l) = true := by decide +kernel
theorem eval_70_17 : (allT fun l => twoPlates blue red blue red red blue blue l) = true := by decide +kernel
theorem eval_70_18 : (allT fun l => twoPlates blue red blue red blue grey grey l) = true := by decide +kernel
theorem eval_70_19 : (allT fun l => twoPlates blue red blue red blue grey red l) = true := by decide +kernel
theorem eval_70_20 : (allT fun l => twoPlates blue red blue red blue grey blue l) = true := by decide +kernel
theorem eval_70_21 : (allT fun l => twoPlates blue red blue red blue red grey l) = true := by decide +kernel
theorem eval_70_22 : (allT fun l => twoPlates blue red blue red blue red red l) = true := by decide +kernel
theorem eval_70_23 : (allT fun l => twoPlates blue red blue red blue red blue l) = true := by decide +kernel
theorem eval_70_24 : (allT fun l => twoPlates blue red blue red blue blue grey l) = true := by decide +kernel
theorem eval_70_25 : (allT fun l => twoPlates blue red blue red blue blue red l) = true := by decide +kernel
theorem eval_70_26 : (allT fun l => twoPlates blue red blue red blue blue blue l) = true := by decide +kernel

theorem batch70 : batch blue red blue red = true := by
  apply join_colours
  intro i j k l
  cases i <;> cases j <;> cases k
  · exact getT eval_70_0 l
  · exact getT eval_70_1 l
  · exact getT eval_70_2 l
  · exact getT eval_70_3 l
  · exact getT eval_70_4 l
  · exact getT eval_70_5 l
  · exact getT eval_70_6 l
  · exact getT eval_70_7 l
  · exact getT eval_70_8 l
  · exact getT eval_70_9 l
  · exact getT eval_70_10 l
  · exact getT eval_70_11 l
  · exact getT eval_70_12 l
  · exact getT eval_70_13 l
  · exact getT eval_70_14 l
  · exact getT eval_70_15 l
  · exact getT eval_70_16 l
  · exact getT eval_70_17 l
  · exact getT eval_70_18 l
  · exact getT eval_70_19 l
  · exact getT eval_70_20 l
  · exact getT eval_70_21 l
  · exact getT eval_70_22 l
  · exact getT eval_70_23 l
  · exact getT eval_70_24 l
  · exact getT eval_70_25 l
  · exact getT eval_70_26 l

theorem eval_71_0 : (twoPlates blue red blue blue grey grey grey grey) = true := by decide +kernel
theorem eval_71_1 : (twoPlates blue red blue blue grey grey grey red) = true := by decide +kernel
theorem eval_71_2 : (twoPlates blue red blue blue grey grey grey blue) = true := by decide +kernel
theorem eval_71_3 : (twoPlates blue red blue blue grey grey red grey) = true := by decide +kernel
theorem eval_71_4 : (twoPlates blue red blue blue grey grey red red) = true := by decide +kernel
theorem eval_71_5 : (twoPlates blue red blue blue grey grey red blue) = true := by decide +kernel
theorem eval_71_6 : (twoPlates blue red blue blue grey grey blue grey) = true := by decide +kernel
theorem eval_71_7 : (twoPlates blue red blue blue grey grey blue red) = true := by decide +kernel
theorem eval_71_8 : (twoPlates blue red blue blue grey grey blue blue) = true := by decide +kernel
theorem eval_71_9 : (twoPlates blue red blue blue grey red grey grey) = true := by decide +kernel
theorem eval_71_10 : (twoPlates blue red blue blue grey red grey red) = true := by decide +kernel
theorem eval_71_11 : (twoPlates blue red blue blue grey red grey blue) = true := by decide +kernel
theorem eval_71_12 : (twoPlates blue red blue blue grey red red grey) = true := by decide +kernel
theorem eval_71_13 : (twoPlates blue red blue blue grey red red red) = true := by decide +kernel
theorem eval_71_14 : (twoPlates blue red blue blue grey red red blue) = true := by decide +kernel
theorem eval_71_15 : (twoPlates blue red blue blue grey red blue grey) = true := by decide +kernel
theorem eval_71_16 : (twoPlates blue red blue blue grey red blue red) = true := by decide +kernel
theorem eval_71_17 : (twoPlates blue red blue blue grey red blue blue) = true := by decide +kernel
theorem eval_71_18 : (twoPlates blue red blue blue grey blue grey grey) = true := by decide +kernel
theorem eval_71_19 : (twoPlates blue red blue blue grey blue grey red) = true := by decide +kernel
theorem eval_71_20 : (twoPlates blue red blue blue grey blue grey blue) = true := by decide +kernel
theorem eval_71_21 : (twoPlates blue red blue blue grey blue red grey) = true := by decide +kernel
theorem eval_71_22 : (twoPlates blue red blue blue grey blue red red) = true := by decide +kernel
theorem eval_71_23 : (twoPlates blue red blue blue grey blue red blue) = true := by decide +kernel
theorem eval_71_24 : (twoPlates blue red blue blue grey blue blue grey) = true := by decide +kernel
theorem eval_71_25 : (twoPlates blue red blue blue grey blue blue red) = true := by decide +kernel
theorem eval_71_26 : (twoPlates blue red blue blue grey blue blue blue) = true := by decide +kernel
theorem eval_71_27 : (twoPlates blue red blue blue red grey grey grey) = true := by decide +kernel
theorem eval_71_28 : (twoPlates blue red blue blue red grey grey red) = true := by decide +kernel
theorem eval_71_29 : (twoPlates blue red blue blue red grey grey blue) = true := by decide +kernel
theorem eval_71_30 : (twoPlates blue red blue blue red grey red grey) = true := by decide +kernel
theorem eval_71_31 : (twoPlates blue red blue blue red grey red red) = true := by decide +kernel
theorem eval_71_32 : (twoPlates blue red blue blue red grey red blue) = true := by decide +kernel
theorem eval_71_33 : (twoPlates blue red blue blue red grey blue grey) = true := by decide +kernel
theorem eval_71_34 : (twoPlates blue red blue blue red grey blue red) = true := by decide +kernel
theorem eval_71_35 : (twoPlates blue red blue blue red grey blue blue) = true := by decide +kernel
theorem eval_71_36 : (twoPlates blue red blue blue red red grey grey) = true := by decide +kernel
theorem eval_71_37 : (twoPlates blue red blue blue red red grey red) = true := by decide +kernel
theorem eval_71_38 : (twoPlates blue red blue blue red red grey blue) = true := by decide +kernel
theorem eval_71_39 : (twoPlates blue red blue blue red red red grey) = true := by decide +kernel
theorem eval_71_40 : (twoPlates blue red blue blue red red red red) = true := by decide +kernel
theorem eval_71_41 : (twoPlates blue red blue blue red red red blue) = true := by decide +kernel
theorem eval_71_42 : (twoPlates blue red blue blue red red blue grey) = true := by decide +kernel
theorem eval_71_43 : (twoPlates blue red blue blue red red blue red) = true := by decide +kernel
theorem eval_71_44 : (twoPlates blue red blue blue red red blue blue) = true := by decide +kernel
theorem eval_71_45 : (twoPlates blue red blue blue red blue grey grey) = true := by decide +kernel
theorem eval_71_46 : (twoPlates blue red blue blue red blue grey red) = true := by decide +kernel
theorem eval_71_47 : (twoPlates blue red blue blue red blue grey blue) = true := by decide +kernel
theorem eval_71_48 : (twoPlates blue red blue blue red blue red grey) = true := by decide +kernel
theorem eval_71_49 : (twoPlates blue red blue blue red blue red red) = true := by decide +kernel
theorem eval_71_50 : (twoPlates blue red blue blue red blue red blue) = true := by decide +kernel
theorem eval_71_51 : (twoPlates blue red blue blue red blue blue grey) = true := by decide +kernel
theorem eval_71_52 : (twoPlates blue red blue blue red blue blue red) = true := by decide +kernel
theorem eval_71_53 : (twoPlates blue red blue blue red blue blue blue) = true := by decide +kernel
theorem eval_71_54 : (twoPlates blue red blue blue blue grey grey grey) = true := by decide +kernel
theorem eval_71_55 : (twoPlates blue red blue blue blue grey grey red) = true := by decide +kernel
theorem eval_71_56 : (twoPlates blue red blue blue blue grey grey blue) = true := by decide +kernel
theorem eval_71_57 : (twoPlates blue red blue blue blue grey red grey) = true := by decide +kernel
theorem eval_71_58 : (twoPlates blue red blue blue blue grey red red) = true := by decide +kernel
theorem eval_71_59 : (twoPlates blue red blue blue blue grey red blue) = true := by decide +kernel
theorem eval_71_60 : (twoPlates blue red blue blue blue grey blue grey) = true := by decide +kernel
theorem eval_71_61 : (twoPlates blue red blue blue blue grey blue red) = true := by decide +kernel
theorem eval_71_62 : (twoPlates blue red blue blue blue grey blue blue) = true := by decide +kernel
theorem eval_71_63 : (twoPlates blue red blue blue blue red grey grey) = true := by decide +kernel
theorem eval_71_64 : (twoPlates blue red blue blue blue red grey red) = true := by decide +kernel
theorem eval_71_65 : (twoPlates blue red blue blue blue red grey blue) = true := by decide +kernel
theorem eval_71_66 : (twoPlates blue red blue blue blue red red grey) = true := by decide +kernel
theorem eval_71_67 : (twoPlates blue red blue blue blue red red red) = true := by decide +kernel
theorem eval_71_68 : (twoPlates blue red blue blue blue red red blue) = true := by decide +kernel
theorem eval_71_69 : (twoPlates blue red blue blue blue red blue grey) = true := by decide +kernel
theorem eval_71_70 : (twoPlates blue red blue blue blue red blue red) = true := by decide +kernel
theorem eval_71_71 : (twoPlates blue red blue blue blue red blue blue) = true := by decide +kernel
theorem eval_71_72 : (twoPlates blue red blue blue blue blue grey grey) = true := by decide +kernel
theorem eval_71_73 : (twoPlates blue red blue blue blue blue grey red) = true := by decide +kernel
theorem eval_71_74 : (twoPlates blue red blue blue blue blue grey blue) = true := by decide +kernel
theorem eval_71_75 : (twoPlates blue red blue blue blue blue red grey) = true := by decide +kernel
theorem eval_71_76 : (twoPlates blue red blue blue blue blue red red) = true := by decide +kernel
theorem eval_71_77 : (twoPlates blue red blue blue blue blue red blue) = true := by decide +kernel
theorem eval_71_78 : (twoPlates blue red blue blue blue blue blue grey) = true := by decide +kernel
theorem eval_71_79 : (twoPlates blue red blue blue blue blue blue red) = true := by decide +kernel
theorem eval_71_80 : (twoPlates blue red blue blue blue blue blue blue) = true := by decide +kernel

theorem batch71 : batch blue red blue blue = true := by
  apply join_colours
  intro i j k l
  cases i <;> cases j <;> cases k <;> cases l
  · exact eval_71_0
  · exact eval_71_1
  · exact eval_71_2
  · exact eval_71_3
  · exact eval_71_4
  · exact eval_71_5
  · exact eval_71_6
  · exact eval_71_7
  · exact eval_71_8
  · exact eval_71_9
  · exact eval_71_10
  · exact eval_71_11
  · exact eval_71_12
  · exact eval_71_13
  · exact eval_71_14
  · exact eval_71_15
  · exact eval_71_16
  · exact eval_71_17
  · exact eval_71_18
  · exact eval_71_19
  · exact eval_71_20
  · exact eval_71_21
  · exact eval_71_22
  · exact eval_71_23
  · exact eval_71_24
  · exact eval_71_25
  · exact eval_71_26
  · exact eval_71_27
  · exact eval_71_28
  · exact eval_71_29
  · exact eval_71_30
  · exact eval_71_31
  · exact eval_71_32
  · exact eval_71_33
  · exact eval_71_34
  · exact eval_71_35
  · exact eval_71_36
  · exact eval_71_37
  · exact eval_71_38
  · exact eval_71_39
  · exact eval_71_40
  · exact eval_71_41
  · exact eval_71_42
  · exact eval_71_43
  · exact eval_71_44
  · exact eval_71_45
  · exact eval_71_46
  · exact eval_71_47
  · exact eval_71_48
  · exact eval_71_49
  · exact eval_71_50
  · exact eval_71_51
  · exact eval_71_52
  · exact eval_71_53
  · exact eval_71_54
  · exact eval_71_55
  · exact eval_71_56
  · exact eval_71_57
  · exact eval_71_58
  · exact eval_71_59
  · exact eval_71_60
  · exact eval_71_61
  · exact eval_71_62
  · exact eval_71_63
  · exact eval_71_64
  · exact eval_71_65
  · exact eval_71_66
  · exact eval_71_67
  · exact eval_71_68
  · exact eval_71_69
  · exact eval_71_70
  · exact eval_71_71
  · exact eval_71_72
  · exact eval_71_73
  · exact eval_71_74
  · exact eval_71_75
  · exact eval_71_76
  · exact eval_71_77
  · exact eval_71_78
  · exact eval_71_79
  · exact eval_71_80

theorem batch72 : batch blue blue grey grey = true := by decide +kernel
theorem batch73 : batch blue blue grey red = true := by decide +kernel
theorem batch74 : batch blue blue grey blue = true := by decide +kernel
theorem batch75 : batch blue blue red grey = true := by decide +kernel
theorem eval_76_0 : (allT fun l => twoPlates blue blue red red grey grey grey l) = true := by decide +kernel
theorem eval_76_1 : (allT fun l => twoPlates blue blue red red grey grey red l) = true := by decide +kernel
theorem eval_76_2 : (allT fun l => twoPlates blue blue red red grey grey blue l) = true := by decide +kernel
theorem eval_76_3 : (allT fun l => twoPlates blue blue red red grey red grey l) = true := by decide +kernel
theorem eval_76_4 : (allT fun l => twoPlates blue blue red red grey red red l) = true := by decide +kernel
theorem eval_76_5 : (allT fun l => twoPlates blue blue red red grey red blue l) = true := by decide +kernel
theorem eval_76_6 : (allT fun l => twoPlates blue blue red red grey blue grey l) = true := by decide +kernel
theorem eval_76_7 : (allT fun l => twoPlates blue blue red red grey blue red l) = true := by decide +kernel
theorem eval_76_8 : (allT fun l => twoPlates blue blue red red grey blue blue l) = true := by decide +kernel
theorem eval_76_9 : (allT fun l => twoPlates blue blue red red red grey grey l) = true := by decide +kernel
theorem eval_76_10 : (allT fun l => twoPlates blue blue red red red grey red l) = true := by decide +kernel
theorem eval_76_11 : (allT fun l => twoPlates blue blue red red red grey blue l) = true := by decide +kernel
theorem eval_76_12 : (allT fun l => twoPlates blue blue red red red red grey l) = true := by decide +kernel
theorem eval_76_13 : (allT fun l => twoPlates blue blue red red red red red l) = true := by decide +kernel
theorem eval_76_14 : (allT fun l => twoPlates blue blue red red red red blue l) = true := by decide +kernel
theorem eval_76_15 : (allT fun l => twoPlates blue blue red red red blue grey l) = true := by decide +kernel
theorem eval_76_16 : (allT fun l => twoPlates blue blue red red red blue red l) = true := by decide +kernel
theorem eval_76_17 : (allT fun l => twoPlates blue blue red red red blue blue l) = true := by decide +kernel
theorem eval_76_18 : (allT fun l => twoPlates blue blue red red blue grey grey l) = true := by decide +kernel
theorem eval_76_19 : (allT fun l => twoPlates blue blue red red blue grey red l) = true := by decide +kernel
theorem eval_76_20 : (allT fun l => twoPlates blue blue red red blue grey blue l) = true := by decide +kernel
theorem eval_76_21 : (allT fun l => twoPlates blue blue red red blue red grey l) = true := by decide +kernel
theorem eval_76_22 : (allT fun l => twoPlates blue blue red red blue red red l) = true := by decide +kernel
theorem eval_76_23 : (allT fun l => twoPlates blue blue red red blue red blue l) = true := by decide +kernel
theorem eval_76_24 : (allT fun l => twoPlates blue blue red red blue blue grey l) = true := by decide +kernel
theorem eval_76_25 : (allT fun l => twoPlates blue blue red red blue blue red l) = true := by decide +kernel
theorem eval_76_26 : (allT fun l => twoPlates blue blue red red blue blue blue l) = true := by decide +kernel

theorem batch76 : batch blue blue red red = true := by
  apply join_colours
  intro i j k l
  cases i <;> cases j <;> cases k
  · exact getT eval_76_0 l
  · exact getT eval_76_1 l
  · exact getT eval_76_2 l
  · exact getT eval_76_3 l
  · exact getT eval_76_4 l
  · exact getT eval_76_5 l
  · exact getT eval_76_6 l
  · exact getT eval_76_7 l
  · exact getT eval_76_8 l
  · exact getT eval_76_9 l
  · exact getT eval_76_10 l
  · exact getT eval_76_11 l
  · exact getT eval_76_12 l
  · exact getT eval_76_13 l
  · exact getT eval_76_14 l
  · exact getT eval_76_15 l
  · exact getT eval_76_16 l
  · exact getT eval_76_17 l
  · exact getT eval_76_18 l
  · exact getT eval_76_19 l
  · exact getT eval_76_20 l
  · exact getT eval_76_21 l
  · exact getT eval_76_22 l
  · exact getT eval_76_23 l
  · exact getT eval_76_24 l
  · exact getT eval_76_25 l
  · exact getT eval_76_26 l

theorem eval_77_0 : (twoPlates blue blue red blue grey grey grey grey) = true := by decide +kernel
theorem eval_77_1 : (twoPlates blue blue red blue grey grey grey red) = true := by decide +kernel
theorem eval_77_2 : (twoPlates blue blue red blue grey grey grey blue) = true := by decide +kernel
theorem eval_77_3 : (twoPlates blue blue red blue grey grey red grey) = true := by decide +kernel
theorem eval_77_4 : (twoPlates blue blue red blue grey grey red red) = true := by decide +kernel
theorem eval_77_5 : (twoPlates blue blue red blue grey grey red blue) = true := by decide +kernel
theorem eval_77_6 : (twoPlates blue blue red blue grey grey blue grey) = true := by decide +kernel
theorem eval_77_7 : (twoPlates blue blue red blue grey grey blue red) = true := by decide +kernel
theorem eval_77_8 : (twoPlates blue blue red blue grey grey blue blue) = true := by decide +kernel
theorem eval_77_9 : (twoPlates blue blue red blue grey red grey grey) = true := by decide +kernel
theorem eval_77_10 : (twoPlates blue blue red blue grey red grey red) = true := by decide +kernel
theorem eval_77_11 : (twoPlates blue blue red blue grey red grey blue) = true := by decide +kernel
theorem eval_77_12 : (twoPlates blue blue red blue grey red red grey) = true := by decide +kernel
theorem eval_77_13 : (twoPlates blue blue red blue grey red red red) = true := by decide +kernel
theorem eval_77_14 : (twoPlates blue blue red blue grey red red blue) = true := by decide +kernel
theorem eval_77_15 : (twoPlates blue blue red blue grey red blue grey) = true := by decide +kernel
theorem eval_77_16 : (twoPlates blue blue red blue grey red blue red) = true := by decide +kernel
theorem eval_77_17 : (twoPlates blue blue red blue grey red blue blue) = true := by decide +kernel
theorem eval_77_18 : (twoPlates blue blue red blue grey blue grey grey) = true := by decide +kernel
theorem eval_77_19 : (twoPlates blue blue red blue grey blue grey red) = true := by decide +kernel
theorem eval_77_20 : (twoPlates blue blue red blue grey blue grey blue) = true := by decide +kernel
theorem eval_77_21 : (twoPlates blue blue red blue grey blue red grey) = true := by decide +kernel
theorem eval_77_22 : (twoPlates blue blue red blue grey blue red red) = true := by decide +kernel
theorem eval_77_23 : (twoPlates blue blue red blue grey blue red blue) = true := by decide +kernel
theorem eval_77_24 : (twoPlates blue blue red blue grey blue blue grey) = true := by decide +kernel
theorem eval_77_25 : (twoPlates blue blue red blue grey blue blue red) = true := by decide +kernel
theorem eval_77_26 : (twoPlates blue blue red blue grey blue blue blue) = true := by decide +kernel
theorem eval_77_27 : (twoPlates blue blue red blue red grey grey grey) = true := by decide +kernel
theorem eval_77_28 : (twoPlates blue blue red blue red grey grey red) = true := by decide +kernel
theorem eval_77_29 : (twoPlates blue blue red blue red grey grey blue) = true := by decide +kernel
theorem eval_77_30 : (twoPlates blue blue red blue red grey red grey) = true := by decide +kernel
theorem eval_77_31 : (twoPlates blue blue red blue red grey red red) = true := by decide +kernel
theorem eval_77_32 : (twoPlates blue blue red blue red grey red blue) = true := by decide +kernel
theorem eval_77_33 : (twoPlates blue blue red blue red grey blue grey) = true := by decide +kernel
theorem eval_77_34 : (twoPlates blue blue red blue red grey blue red) = true := by decide +kernel
theorem eval_77_35 : (twoPlates blue blue red blue red grey blue blue) = true := by decide +kernel
theorem eval_77_36 : (twoPlates blue blue red blue red red grey grey) = true := by decide +kernel
theorem eval_77_37 : (twoPlates blue blue red blue red red grey red) = true := by decide +kernel
theorem eval_77_38 : (twoPlates blue blue red blue red red grey blue) = true := by decide +kernel
theorem eval_77_39 : (twoPlates blue blue red blue red red red grey) = true := by decide +kernel
theorem eval_77_40 : (twoPlates blue blue red blue red red red red) = true := by decide +kernel
theorem eval_77_41 : (twoPlates blue blue red blue red red red blue) = true := by decide +kernel
theorem eval_77_42 : (twoPlates blue blue red blue red red blue grey) = true := by decide +kernel
theorem eval_77_43 : (twoPlates blue blue red blue red red blue red) = true := by decide +kernel
theorem eval_77_44 : (twoPlates blue blue red blue red red blue blue) = true := by decide +kernel
theorem eval_77_45 : (twoPlates blue blue red blue red blue grey grey) = true := by decide +kernel
theorem eval_77_46 : (twoPlates blue blue red blue red blue grey red) = true := by decide +kernel
theorem eval_77_47 : (twoPlates blue blue red blue red blue grey blue) = true := by decide +kernel
theorem eval_77_48 : (twoPlates blue blue red blue red blue red grey) = true := by decide +kernel
theorem eval_77_49 : (twoPlates blue blue red blue red blue red red) = true := by decide +kernel
theorem eval_77_50 : (twoPlates blue blue red blue red blue red blue) = true := by decide +kernel
theorem eval_77_51 : (twoPlates blue blue red blue red blue blue grey) = true := by decide +kernel
theorem eval_77_52 : (twoPlates blue blue red blue red blue blue red) = true := by decide +kernel
theorem eval_77_53 : (twoPlates blue blue red blue red blue blue blue) = true := by decide +kernel
theorem eval_77_54 : (twoPlates blue blue red blue blue grey grey grey) = true := by decide +kernel
theorem eval_77_55 : (twoPlates blue blue red blue blue grey grey red) = true := by decide +kernel
theorem eval_77_56 : (twoPlates blue blue red blue blue grey grey blue) = true := by decide +kernel
theorem eval_77_57 : (twoPlates blue blue red blue blue grey red grey) = true := by decide +kernel
theorem eval_77_58 : (twoPlates blue blue red blue blue grey red red) = true := by decide +kernel
theorem eval_77_59 : (twoPlates blue blue red blue blue grey red blue) = true := by decide +kernel
theorem eval_77_60 : (twoPlates blue blue red blue blue grey blue grey) = true := by decide +kernel
theorem eval_77_61 : (twoPlates blue blue red blue blue grey blue red) = true := by decide +kernel
theorem eval_77_62 : (twoPlates blue blue red blue blue grey blue blue) = true := by decide +kernel
theorem eval_77_63 : (twoPlates blue blue red blue blue red grey grey) = true := by decide +kernel
theorem eval_77_64 : (twoPlates blue blue red blue blue red grey red) = true := by decide +kernel
theorem eval_77_65 : (twoPlates blue blue red blue blue red grey blue) = true := by decide +kernel
theorem eval_77_66 : (twoPlates blue blue red blue blue red red grey) = true := by decide +kernel
theorem eval_77_67 : (twoPlates blue blue red blue blue red red red) = true := by decide +kernel
theorem eval_77_68 : (twoPlates blue blue red blue blue red red blue) = true := by decide +kernel
theorem eval_77_69 : (twoPlates blue blue red blue blue red blue grey) = true := by decide +kernel
theorem eval_77_70 : (twoPlates blue blue red blue blue red blue red) = true := by decide +kernel
theorem eval_77_71 : (twoPlates blue blue red blue blue red blue blue) = true := by decide +kernel
theorem eval_77_72 : (twoPlates blue blue red blue blue blue grey grey) = true := by decide +kernel
theorem eval_77_73 : (twoPlates blue blue red blue blue blue grey red) = true := by decide +kernel
theorem eval_77_74 : (twoPlates blue blue red blue blue blue grey blue) = true := by decide +kernel
theorem eval_77_75 : (twoPlates blue blue red blue blue blue red grey) = true := by decide +kernel
theorem eval_77_76 : (twoPlates blue blue red blue blue blue red red) = true := by decide +kernel
theorem eval_77_77 : (twoPlates blue blue red blue blue blue red blue) = true := by decide +kernel
theorem eval_77_78 : (twoPlates blue blue red blue blue blue blue grey) = true := by decide +kernel
theorem eval_77_79 : (twoPlates blue blue red blue blue blue blue red) = true := by decide +kernel
theorem eval_77_80 : (twoPlates blue blue red blue blue blue blue blue) = true := by decide +kernel

theorem batch77 : batch blue blue red blue = true := by
  apply join_colours
  intro i j k l
  cases i <;> cases j <;> cases k <;> cases l
  · exact eval_77_0
  · exact eval_77_1
  · exact eval_77_2
  · exact eval_77_3
  · exact eval_77_4
  · exact eval_77_5
  · exact eval_77_6
  · exact eval_77_7
  · exact eval_77_8
  · exact eval_77_9
  · exact eval_77_10
  · exact eval_77_11
  · exact eval_77_12
  · exact eval_77_13
  · exact eval_77_14
  · exact eval_77_15
  · exact eval_77_16
  · exact eval_77_17
  · exact eval_77_18
  · exact eval_77_19
  · exact eval_77_20
  · exact eval_77_21
  · exact eval_77_22
  · exact eval_77_23
  · exact eval_77_24
  · exact eval_77_25
  · exact eval_77_26
  · exact eval_77_27
  · exact eval_77_28
  · exact eval_77_29
  · exact eval_77_30
  · exact eval_77_31
  · exact eval_77_32
  · exact eval_77_33
  · exact eval_77_34
  · exact eval_77_35
  · exact eval_77_36
  · exact eval_77_37
  · exact eval_77_38
  · exact eval_77_39
  · exact eval_77_40
  · exact eval_77_41
  · exact eval_77_42
  · exact eval_77_43
  · exact eval_77_44
  · exact eval_77_45
  · exact eval_77_46
  · exact eval_77_47
  · exact eval_77_48
  · exact eval_77_49
  · exact eval_77_50
  · exact eval_77_51
  · exact eval_77_52
  · exact eval_77_53
  · exact eval_77_54
  · exact eval_77_55
  · exact eval_77_56
  · exact eval_77_57
  · exact eval_77_58
  · exact eval_77_59
  · exact eval_77_60
  · exact eval_77_61
  · exact eval_77_62
  · exact eval_77_63
  · exact eval_77_64
  · exact eval_77_65
  · exact eval_77_66
  · exact eval_77_67
  · exact eval_77_68
  · exact eval_77_69
  · exact eval_77_70
  · exact eval_77_71
  · exact eval_77_72
  · exact eval_77_73
  · exact eval_77_74
  · exact eval_77_75
  · exact eval_77_76
  · exact eval_77_77
  · exact eval_77_78
  · exact eval_77_79
  · exact eval_77_80

theorem batch78 : batch blue blue blue grey = true := by decide +kernel
theorem eval_79_0 : (allT fun l => twoPlates blue blue blue red grey grey grey l) = true := by decide +kernel
theorem eval_79_1 : (allT fun l => twoPlates blue blue blue red grey grey red l) = true := by decide +kernel
theorem eval_79_2 : (allT fun l => twoPlates blue blue blue red grey grey blue l) = true := by decide +kernel
theorem eval_79_3 : (allT fun l => twoPlates blue blue blue red grey red grey l) = true := by decide +kernel
theorem eval_79_4 : (allT fun l => twoPlates blue blue blue red grey red red l) = true := by decide +kernel
theorem eval_79_5 : (allT fun l => twoPlates blue blue blue red grey red blue l) = true := by decide +kernel
theorem eval_79_6 : (allT fun l => twoPlates blue blue blue red grey blue grey l) = true := by decide +kernel
theorem eval_79_7 : (allT fun l => twoPlates blue blue blue red grey blue red l) = true := by decide +kernel
theorem eval_79_8 : (allT fun l => twoPlates blue blue blue red grey blue blue l) = true := by decide +kernel
theorem eval_79_9 : (allT fun l => twoPlates blue blue blue red red grey grey l) = true := by decide +kernel
theorem eval_79_10 : (allT fun l => twoPlates blue blue blue red red grey red l) = true := by decide +kernel
theorem eval_79_11 : (allT fun l => twoPlates blue blue blue red red grey blue l) = true := by decide +kernel
theorem eval_79_12 : (allT fun l => twoPlates blue blue blue red red red grey l) = true := by decide +kernel
theorem eval_79_13 : (allT fun l => twoPlates blue blue blue red red red red l) = true := by decide +kernel
theorem eval_79_14 : (allT fun l => twoPlates blue blue blue red red red blue l) = true := by decide +kernel
theorem eval_79_15 : (allT fun l => twoPlates blue blue blue red red blue grey l) = true := by decide +kernel
theorem eval_79_16 : (allT fun l => twoPlates blue blue blue red red blue red l) = true := by decide +kernel
theorem eval_79_17 : (allT fun l => twoPlates blue blue blue red red blue blue l) = true := by decide +kernel
theorem eval_79_18 : (allT fun l => twoPlates blue blue blue red blue grey grey l) = true := by decide +kernel
theorem eval_79_19 : (allT fun l => twoPlates blue blue blue red blue grey red l) = true := by decide +kernel
theorem eval_79_20 : (allT fun l => twoPlates blue blue blue red blue grey blue l) = true := by decide +kernel
theorem eval_79_21 : (allT fun l => twoPlates blue blue blue red blue red grey l) = true := by decide +kernel
theorem eval_79_22 : (allT fun l => twoPlates blue blue blue red blue red red l) = true := by decide +kernel
theorem eval_79_23 : (allT fun l => twoPlates blue blue blue red blue red blue l) = true := by decide +kernel
theorem eval_79_24 : (allT fun l => twoPlates blue blue blue red blue blue grey l) = true := by decide +kernel
theorem eval_79_25 : (allT fun l => twoPlates blue blue blue red blue blue red l) = true := by decide +kernel
theorem eval_79_26 : (allT fun l => twoPlates blue blue blue red blue blue blue l) = true := by decide +kernel

theorem batch79 : batch blue blue blue red = true := by
  apply join_colours
  intro i j k l
  cases i <;> cases j <;> cases k
  · exact getT eval_79_0 l
  · exact getT eval_79_1 l
  · exact getT eval_79_2 l
  · exact getT eval_79_3 l
  · exact getT eval_79_4 l
  · exact getT eval_79_5 l
  · exact getT eval_79_6 l
  · exact getT eval_79_7 l
  · exact getT eval_79_8 l
  · exact getT eval_79_9 l
  · exact getT eval_79_10 l
  · exact getT eval_79_11 l
  · exact getT eval_79_12 l
  · exact getT eval_79_13 l
  · exact getT eval_79_14 l
  · exact getT eval_79_15 l
  · exact getT eval_79_16 l
  · exact getT eval_79_17 l
  · exact getT eval_79_18 l
  · exact getT eval_79_19 l
  · exact getT eval_79_20 l
  · exact getT eval_79_21 l
  · exact getT eval_79_22 l
  · exact getT eval_79_23 l
  · exact getT eval_79_24 l
  · exact getT eval_79_25 l
  · exact getT eval_79_26 l

theorem eval_80_0 : (twoPlates blue blue blue blue grey grey grey grey) = true := by decide +kernel
theorem eval_80_1 : (twoPlates blue blue blue blue grey grey grey red) = true := by decide +kernel
theorem eval_80_2 : (twoPlates blue blue blue blue grey grey grey blue) = true := by decide +kernel
theorem eval_80_3 : (twoPlates blue blue blue blue grey grey red grey) = true := by decide +kernel
theorem eval_80_4 : (twoPlates blue blue blue blue grey grey red red) = true := by decide +kernel
theorem eval_80_5 : (twoPlates blue blue blue blue grey grey red blue) = true := by decide +kernel
theorem eval_80_6 : (twoPlates blue blue blue blue grey grey blue grey) = true := by decide +kernel
theorem eval_80_7 : (twoPlates blue blue blue blue grey grey blue red) = true := by decide +kernel
theorem eval_80_8 : (twoPlates blue blue blue blue grey grey blue blue) = true := by decide +kernel
theorem eval_80_9 : (twoPlates blue blue blue blue grey red grey grey) = true := by decide +kernel
theorem eval_80_10 : (twoPlates blue blue blue blue grey red grey red) = true := by decide +kernel
theorem eval_80_11 : (twoPlates blue blue blue blue grey red grey blue) = true := by decide +kernel
theorem eval_80_12 : (twoPlates blue blue blue blue grey red red grey) = true := by decide +kernel
theorem eval_80_13 : (twoPlates blue blue blue blue grey red red red) = true := by decide +kernel
theorem eval_80_14 : (twoPlates blue blue blue blue grey red red blue) = true := by decide +kernel
theorem eval_80_15 : (twoPlates blue blue blue blue grey red blue grey) = true := by decide +kernel
theorem eval_80_16 : (twoPlates blue blue blue blue grey red blue red) = true := by decide +kernel
theorem eval_80_17 : (twoPlates blue blue blue blue grey red blue blue) = true := by decide +kernel
theorem eval_80_18 : (twoPlates blue blue blue blue grey blue grey grey) = true := by decide +kernel
theorem eval_80_19 : (twoPlates blue blue blue blue grey blue grey red) = true := by decide +kernel
theorem eval_80_20 : (twoPlates blue blue blue blue grey blue grey blue) = true := by decide +kernel
theorem eval_80_21 : (twoPlates blue blue blue blue grey blue red grey) = true := by decide +kernel
theorem eval_80_22 : (twoPlates blue blue blue blue grey blue red red) = true := by decide +kernel
theorem eval_80_23 : (twoPlates blue blue blue blue grey blue red blue) = true := by decide +kernel
theorem eval_80_24 : (twoPlates blue blue blue blue grey blue blue grey) = true := by decide +kernel
theorem eval_80_25 : (twoPlates blue blue blue blue grey blue blue red) = true := by decide +kernel
theorem eval_80_26 : (twoPlates blue blue blue blue grey blue blue blue) = true := by decide +kernel
theorem eval_80_27 : (twoPlates blue blue blue blue red grey grey grey) = true := by decide +kernel
theorem eval_80_28 : (twoPlates blue blue blue blue red grey grey red) = true := by decide +kernel
theorem eval_80_29 : (twoPlates blue blue blue blue red grey grey blue) = true := by decide +kernel
theorem eval_80_30 : (twoPlates blue blue blue blue red grey red grey) = true := by decide +kernel
theorem eval_80_31 : (twoPlates blue blue blue blue red grey red red) = true := by decide +kernel
theorem eval_80_32 : (twoPlates blue blue blue blue red grey red blue) = true := by decide +kernel
theorem eval_80_33 : (twoPlates blue blue blue blue red grey blue grey) = true := by decide +kernel
theorem eval_80_34 : (twoPlates blue blue blue blue red grey blue red) = true := by decide +kernel
theorem eval_80_35 : (twoPlates blue blue blue blue red grey blue blue) = true := by decide +kernel
theorem eval_80_36 : (twoPlates blue blue blue blue red red grey grey) = true := by decide +kernel
theorem eval_80_37 : (twoPlates blue blue blue blue red red grey red) = true := by decide +kernel
theorem eval_80_38 : (twoPlates blue blue blue blue red red grey blue) = true := by decide +kernel
theorem eval_80_39 : (twoPlates blue blue blue blue red red red grey) = true := by decide +kernel
theorem eval_80_40 : (twoPlates blue blue blue blue red red red red) = true := by decide +kernel
theorem eval_80_41 : (twoPlates blue blue blue blue red red red blue) = true := by decide +kernel
theorem eval_80_42 : (twoPlates blue blue blue blue red red blue grey) = true := by decide +kernel
theorem eval_80_43 : (twoPlates blue blue blue blue red red blue red) = true := by decide +kernel
theorem eval_80_44 : (twoPlates blue blue blue blue red red blue blue) = true := by decide +kernel
theorem eval_80_45 : (twoPlates blue blue blue blue red blue grey grey) = true := by decide +kernel
theorem eval_80_46 : (twoPlates blue blue blue blue red blue grey red) = true := by decide +kernel
theorem eval_80_47 : (twoPlates blue blue blue blue red blue grey blue) = true := by decide +kernel
theorem eval_80_48 : (twoPlates blue blue blue blue red blue red grey) = true := by decide +kernel
theorem eval_80_49 : (twoPlates blue blue blue blue red blue red red) = true := by decide +kernel
theorem eval_80_50 : (twoPlates blue blue blue blue red blue red blue) = true := by decide +kernel
theorem eval_80_51 : (twoPlates blue blue blue blue red blue blue grey) = true := by decide +kernel
theorem eval_80_52 : (twoPlates blue blue blue blue red blue blue red) = true := by decide +kernel
theorem eval_80_53 : (twoPlates blue blue blue blue red blue blue blue) = true := by decide +kernel
theorem eval_80_54 : (twoPlates blue blue blue blue blue grey grey grey) = true := by decide +kernel
theorem eval_80_55 : (twoPlates blue blue blue blue blue grey grey red) = true := by decide +kernel
theorem eval_80_56 : (twoPlates blue blue blue blue blue grey grey blue) = true := by decide +kernel
theorem eval_80_57 : (twoPlates blue blue blue blue blue grey red grey) = true := by decide +kernel
theorem eval_80_58 : (twoPlates blue blue blue blue blue grey red red) = true := by decide +kernel
theorem eval_80_59 : (twoPlates blue blue blue blue blue grey red blue) = true := by decide +kernel
theorem eval_80_60 : (twoPlates blue blue blue blue blue grey blue grey) = true := by decide +kernel
theorem eval_80_61 : (twoPlates blue blue blue blue blue grey blue red) = true := by decide +kernel
theorem eval_80_62 : (twoPlates blue blue blue blue blue grey blue blue) = true := by decide +kernel
theorem eval_80_63 : (twoPlates blue blue blue blue blue red grey grey) = true := by decide +kernel
theorem eval_80_64 : (twoPlates blue blue blue blue blue red grey red) = true := by decide +kernel
theorem eval_80_65 : (twoPlates blue blue blue blue blue red grey blue) = true := by decide +kernel
theorem eval_80_66 : (twoPlates blue blue blue blue blue red red grey) = true := by decide +kernel
theorem eval_80_67 : (twoPlates blue blue blue blue blue red red red) = true := by decide +kernel
theorem eval_80_68 : (twoPlates blue blue blue blue blue red red blue) = true := by decide +kernel
theorem eval_80_69 : (twoPlates blue blue blue blue blue red blue grey) = true := by decide +kernel
theorem eval_80_70 : (twoPlates blue blue blue blue blue red blue red) = true := by decide +kernel
theorem eval_80_71 : (twoPlates blue blue blue blue blue red blue blue) = true := by decide +kernel
theorem eval_80_72 : (twoPlates blue blue blue blue blue blue grey grey) = true := by decide +kernel
theorem eval_80_73 : (twoPlates blue blue blue blue blue blue grey red) = true := by decide +kernel
theorem eval_80_74 : (twoPlates blue blue blue blue blue blue grey blue) = true := by decide +kernel
theorem eval_80_75 : (twoPlates blue blue blue blue blue blue red grey) = true := by decide +kernel
theorem eval_80_76 : (twoPlates blue blue blue blue blue blue red red) = true := by decide +kernel
theorem eval_80_77 : (twoPlates blue blue blue blue blue blue red blue) = true := by decide +kernel
theorem eval_80_78 : (twoPlates blue blue blue blue blue blue blue grey) = true := by decide +kernel
theorem eval_80_79 : (twoPlates blue blue blue blue blue blue blue red) = true := by decide +kernel
theorem eval_80_80 : (twoPlates blue blue blue blue blue blue blue blue) = true := by decide +kernel

theorem batch80 : batch blue blue blue blue = true := by
  apply join_colours
  intro i j k l
  cases i <;> cases j <;> cases k <;> cases l
  · exact eval_80_0
  · exact eval_80_1
  · exact eval_80_2
  · exact eval_80_3
  · exact eval_80_4
  · exact eval_80_5
  · exact eval_80_6
  · exact eval_80_7
  · exact eval_80_8
  · exact eval_80_9
  · exact eval_80_10
  · exact eval_80_11
  · exact eval_80_12
  · exact eval_80_13
  · exact eval_80_14
  · exact eval_80_15
  · exact eval_80_16
  · exact eval_80_17
  · exact eval_80_18
  · exact eval_80_19
  · exact eval_80_20
  · exact eval_80_21
  · exact eval_80_22
  · exact eval_80_23
  · exact eval_80_24
  · exact eval_80_25
  · exact eval_80_26
  · exact eval_80_27
  · exact eval_80_28
  · exact eval_80_29
  · exact eval_80_30
  · exact eval_80_31
  · exact eval_80_32
  · exact eval_80_33
  · exact eval_80_34
  · exact eval_80_35
  · exact eval_80_36
  · exact eval_80_37
  · exact eval_80_38
  · exact eval_80_39
  · exact eval_80_40
  · exact eval_80_41
  · exact eval_80_42
  · exact eval_80_43
  · exact eval_80_44
  · exact eval_80_45
  · exact eval_80_46
  · exact eval_80_47
  · exact eval_80_48
  · exact eval_80_49
  · exact eval_80_50
  · exact eval_80_51
  · exact eval_80_52
  · exact eval_80_53
  · exact eval_80_54
  · exact eval_80_55
  · exact eval_80_56
  · exact eval_80_57
  · exact eval_80_58
  · exact eval_80_59
  · exact eval_80_60
  · exact eval_80_61
  · exact eval_80_62
  · exact eval_80_63
  · exact eval_80_64
  · exact eval_80_65
  · exact eval_80_66
  · exact eval_80_67
  · exact eval_80_68
  · exact eval_80_69
  · exact eval_80_70
  · exact eval_80_71
  · exact eval_80_72
  · exact eval_80_73
  · exact eval_80_74
  · exact eval_80_75
  · exact eval_80_76
  · exact eval_80_77
  · exact eval_80_78
  · exact eval_80_79
  · exact eval_80_80


theorem every_batch (a b c d : Tone) : batch a b c d = true := by
    cases a <;> cases b <;> cases c <;> cases d
    · exact batch0
    · exact batch1
    · exact batch2
    · exact batch3
    · exact batch4
    · exact batch5
    · exact batch6
    · exact batch7
    · exact batch8
    · exact batch9
    · exact batch10
    · exact batch11
    · exact batch12
    · exact batch13
    · exact batch14
    · exact batch15
    · exact batch16
    · exact batch17
    · exact batch18
    · exact batch19
    · exact batch20
    · exact batch21
    · exact batch22
    · exact batch23
    · exact batch24
    · exact batch25
    · exact batch26
    · exact batch27
    · exact batch28
    · exact batch29
    · exact batch30
    · exact batch31
    · exact batch32
    · exact batch33
    · exact batch34
    · exact batch35
    · exact batch36
    · exact batch37
    · exact batch38
    · exact batch39
    · exact batch40
    · exact batch41
    · exact batch42
    · exact batch43
    · exact batch44
    · exact batch45
    · exact batch46
    · exact batch47
    · exact batch48
    · exact batch49
    · exact batch50
    · exact batch51
    · exact batch52
    · exact batch53
    · exact batch54
    · exact batch55
    · exact batch56
    · exact batch57
    · exact batch58
    · exact batch59
    · exact batch60
    · exact batch61
    · exact batch62
    · exact batch63
    · exact batch64
    · exact batch65
    · exact batch66
    · exact batch67
    · exact batch68
    · exact batch69
    · exact batch70
    · exact batch71
    · exact batch72
    · exact batch73
    · exact batch74
    · exact batch75
    · exact batch76
    · exact batch77
    · exact batch78
    · exact batch79
    · exact batch80

theorem local_nonnegative (P T : Plate) (X : Links)
    (p : legal P) (t : legal T) (x : matchesAt P T X) :
    216000000000 ≤ total P T X :=
  sufficient every_batch P T X p t x

#print axioms CubeSquare.Incidence.every_batch
#print axioms CubeSquare.Incidence.local_nonnegative
end
end CubeSquare.Incidence
