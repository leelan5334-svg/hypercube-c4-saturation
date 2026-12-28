import CubeIncidence.Tables

namespace CubeSquare.Incidence
open Tone
noncomputable section

def term (x y : Tone) (e : Bool) (p q : Wing) : ℤ :=
  base x e p q - dot (vec x y e p) (vec x y e q)

def fee (x y : Tone) : ℤ := 9000000000 * ((live x).toNat + ((live y).toNat:ℤ))

def fits (x y : Tone) (e : Bool) (p q : Wing) : Bool :=
  decide ((cell x y e p q:ℤ) = 18000000000 + term x y e p q + term y x e p.rev q.rev) &&
  (e && !live x || decide (0 ≤ term x y e p q + fee x y))

def zone (x y : Tone) (e : Bool) := allW fun p => allW fun q => fits x y e p q

set_option maxHeartbeats 24000000
set_option maxRecDepth 8192

/- Split each finite calculation into small kernel declarations.
The allB/allT quantifiers are reassembled by the two introduction
lemmas. No executable decision procedure outside the kernel is used. -/
theorem allB_of {f : Bool → Bool} (h : ∀ v, f v) : allB f := by
  exact Bool.and_eq_true_iff.mpr ⟨h false,h true⟩

theorem allT_of {f : Tone → Bool} (h : ∀ v, f v) : allT f := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨h grey,h red⟩,h blue⟩

def partialZone (x y : Tone) (e a b c : Bool) : Bool :=
  allT fun u => allT fun v => allW fun q => fits x y e ⟨a,b,c,u,v⟩ q

theorem zone_of (x y : Tone) (e : Bool) (cut : ∀ a b c, partialZone x y e a b c) :
    zone x y e := by
  unfold zone allW
  apply allB_of
  intro a
  apply allB_of
  intro b
  apply allB_of
  exact cut a b

theorem ok_ggf_0 : partialZone grey grey false false false false = true := by decide +kernel
theorem ok_ggf_1 : partialZone grey grey false false false true = true := by decide +kernel
theorem ok_ggf_2 : partialZone grey grey false false true false = true := by decide +kernel
theorem ok_ggf_3 : partialZone grey grey false false true true = true := by decide +kernel
theorem ok_ggf_4 : partialZone grey grey false true false false = true := by decide +kernel
theorem ok_ggf_5 : partialZone grey grey false true false true = true := by decide +kernel
theorem ok_ggf_6 : partialZone grey grey false true true false = true := by decide +kernel
theorem ok_ggf_7 : partialZone grey grey false true true true = true := by decide +kernel

theorem ok_ggf : zone grey grey false = true := by
  apply zone_of
  intro a b c
  cases a <;> cases b <;> cases c
  · exact ok_ggf_0
  · exact ok_ggf_1
  · exact ok_ggf_2
  · exact ok_ggf_3
  · exact ok_ggf_4
  · exact ok_ggf_5
  · exact ok_ggf_6
  · exact ok_ggf_7

theorem ok_ggt_0 : partialZone grey grey true false false false = true := by decide +kernel
theorem ok_ggt_1 : partialZone grey grey true false false true = true := by decide +kernel
theorem ok_ggt_2 : partialZone grey grey true false true false = true := by decide +kernel
theorem ok_ggt_3 : partialZone grey grey true false true true = true := by decide +kernel
theorem ok_ggt_4 : partialZone grey grey true true false false = true := by decide +kernel
theorem ok_ggt_5 : partialZone grey grey true true false true = true := by decide +kernel
theorem ok_ggt_6 : partialZone grey grey true true true false = true := by decide +kernel
theorem ok_ggt_7 : partialZone grey grey true true true true = true := by decide +kernel

theorem ok_ggt : zone grey grey true = true := by
  apply zone_of
  intro a b c
  cases a <;> cases b <;> cases c
  · exact ok_ggt_0
  · exact ok_ggt_1
  · exact ok_ggt_2
  · exact ok_ggt_3
  · exact ok_ggt_4
  · exact ok_ggt_5
  · exact ok_ggt_6
  · exact ok_ggt_7

theorem ok_grf_0 : partialZone grey red false false false false = true := by decide +kernel
theorem ok_grf_1 : partialZone grey red false false false true = true := by decide +kernel
theorem ok_grf_2 : partialZone grey red false false true false = true := by decide +kernel
theorem ok_grf_3 : partialZone grey red false false true true = true := by decide +kernel
theorem ok_grf_4 : partialZone grey red false true false false = true := by decide +kernel
theorem ok_grf_5 : partialZone grey red false true false true = true := by decide +kernel
theorem ok_grf_6 : partialZone grey red false true true false = true := by decide +kernel
theorem ok_grf_7 : partialZone grey red false true true true = true := by decide +kernel

theorem ok_grf : zone grey red false = true := by
  apply zone_of
  intro a b c
  cases a <;> cases b <;> cases c
  · exact ok_grf_0
  · exact ok_grf_1
  · exact ok_grf_2
  · exact ok_grf_3
  · exact ok_grf_4
  · exact ok_grf_5
  · exact ok_grf_6
  · exact ok_grf_7

theorem ok_grt_0 : partialZone grey red true false false false = true := by decide +kernel
theorem ok_grt_1 : partialZone grey red true false false true = true := by decide +kernel
theorem ok_grt_2 : partialZone grey red true false true false = true := by decide +kernel
theorem ok_grt_3 : partialZone grey red true false true true = true := by decide +kernel
theorem ok_grt_4 : partialZone grey red true true false false = true := by decide +kernel
theorem ok_grt_5 : partialZone grey red true true false true = true := by decide +kernel
theorem ok_grt_6 : partialZone grey red true true true false = true := by decide +kernel
theorem ok_grt_7 : partialZone grey red true true true true = true := by decide +kernel

theorem ok_grt : zone grey red true = true := by
  apply zone_of
  intro a b c
  cases a <;> cases b <;> cases c
  · exact ok_grt_0
  · exact ok_grt_1
  · exact ok_grt_2
  · exact ok_grt_3
  · exact ok_grt_4
  · exact ok_grt_5
  · exact ok_grt_6
  · exact ok_grt_7

theorem ok_gbf_0 : partialZone grey blue false false false false = true := by decide +kernel
theorem ok_gbf_1 : partialZone grey blue false false false true = true := by decide +kernel
theorem ok_gbf_2 : partialZone grey blue false false true false = true := by decide +kernel
theorem ok_gbf_3 : partialZone grey blue false false true true = true := by decide +kernel
theorem ok_gbf_4 : partialZone grey blue false true false false = true := by decide +kernel
theorem ok_gbf_5 : partialZone grey blue false true false true = true := by decide +kernel
theorem ok_gbf_6 : partialZone grey blue false true true false = true := by decide +kernel
theorem ok_gbf_7 : partialZone grey blue false true true true = true := by decide +kernel

theorem ok_gbf : zone grey blue false = true := by
  apply zone_of
  intro a b c
  cases a <;> cases b <;> cases c
  · exact ok_gbf_0
  · exact ok_gbf_1
  · exact ok_gbf_2
  · exact ok_gbf_3
  · exact ok_gbf_4
  · exact ok_gbf_5
  · exact ok_gbf_6
  · exact ok_gbf_7

theorem ok_gbt_0 : partialZone grey blue true false false false = true := by decide +kernel
theorem ok_gbt_1 : partialZone grey blue true false false true = true := by decide +kernel
theorem ok_gbt_2 : partialZone grey blue true false true false = true := by decide +kernel
theorem ok_gbt_3 : partialZone grey blue true false true true = true := by decide +kernel
theorem ok_gbt_4 : partialZone grey blue true true false false = true := by decide +kernel
theorem ok_gbt_5 : partialZone grey blue true true false true = true := by decide +kernel
theorem ok_gbt_6 : partialZone grey blue true true true false = true := by decide +kernel
theorem ok_gbt_7 : partialZone grey blue true true true true = true := by decide +kernel

theorem ok_gbt : zone grey blue true = true := by
  apply zone_of
  intro a b c
  cases a <;> cases b <;> cases c
  · exact ok_gbt_0
  · exact ok_gbt_1
  · exact ok_gbt_2
  · exact ok_gbt_3
  · exact ok_gbt_4
  · exact ok_gbt_5
  · exact ok_gbt_6
  · exact ok_gbt_7

theorem ok_rgf_0 : partialZone red grey false false false false = true := by decide +kernel
theorem ok_rgf_1 : partialZone red grey false false false true = true := by decide +kernel
theorem ok_rgf_2 : partialZone red grey false false true false = true := by decide +kernel
theorem ok_rgf_3 : partialZone red grey false false true true = true := by decide +kernel
theorem ok_rgf_4 : partialZone red grey false true false false = true := by decide +kernel
theorem ok_rgf_5 : partialZone red grey false true false true = true := by decide +kernel
theorem ok_rgf_6 : partialZone red grey false true true false = true := by decide +kernel
theorem ok_rgf_7 : partialZone red grey false true true true = true := by decide +kernel

theorem ok_rgf : zone red grey false = true := by
  apply zone_of
  intro a b c
  cases a <;> cases b <;> cases c
  · exact ok_rgf_0
  · exact ok_rgf_1
  · exact ok_rgf_2
  · exact ok_rgf_3
  · exact ok_rgf_4
  · exact ok_rgf_5
  · exact ok_rgf_6
  · exact ok_rgf_7

theorem ok_rgt_0 : partialZone red grey true false false false = true := by decide +kernel
theorem ok_rgt_1 : partialZone red grey true false false true = true := by decide +kernel
theorem ok_rgt_2 : partialZone red grey true false true false = true := by decide +kernel
theorem ok_rgt_3 : partialZone red grey true false true true = true := by decide +kernel
theorem ok_rgt_4 : partialZone red grey true true false false = true := by decide +kernel
theorem ok_rgt_5 : partialZone red grey true true false true = true := by decide +kernel
theorem ok_rgt_6 : partialZone red grey true true true false = true := by decide +kernel
theorem ok_rgt_7 : partialZone red grey true true true true = true := by decide +kernel

theorem ok_rgt : zone red grey true = true := by
  apply zone_of
  intro a b c
  cases a <;> cases b <;> cases c
  · exact ok_rgt_0
  · exact ok_rgt_1
  · exact ok_rgt_2
  · exact ok_rgt_3
  · exact ok_rgt_4
  · exact ok_rgt_5
  · exact ok_rgt_6
  · exact ok_rgt_7

theorem ok_rrf_0 : partialZone red red false false false false = true := by decide +kernel
theorem ok_rrf_1 : partialZone red red false false false true = true := by decide +kernel
theorem ok_rrf_2 : partialZone red red false false true false = true := by decide +kernel
theorem ok_rrf_3 : partialZone red red false false true true = true := by decide +kernel
theorem ok_rrf_4 : partialZone red red false true false false = true := by decide +kernel
theorem ok_rrf_5 : partialZone red red false true false true = true := by decide +kernel
theorem ok_rrf_6 : partialZone red red false true true false = true := by decide +kernel
theorem ok_rrf_7 : partialZone red red false true true true = true := by decide +kernel

theorem ok_rrf : zone red red false = true := by
  apply zone_of
  intro a b c
  cases a <;> cases b <;> cases c
  · exact ok_rrf_0
  · exact ok_rrf_1
  · exact ok_rrf_2
  · exact ok_rrf_3
  · exact ok_rrf_4
  · exact ok_rrf_5
  · exact ok_rrf_6
  · exact ok_rrf_7

theorem ok_rrt_0 : partialZone red red true false false false = true := by decide +kernel
theorem ok_rrt_1 : partialZone red red true false false true = true := by decide +kernel
theorem ok_rrt_2 : partialZone red red true false true false = true := by decide +kernel
theorem ok_rrt_3 : partialZone red red true false true true = true := by decide +kernel
theorem ok_rrt_4 : partialZone red red true true false false = true := by decide +kernel
theorem ok_rrt_5 : partialZone red red true true false true = true := by decide +kernel
theorem ok_rrt_6 : partialZone red red true true true false = true := by decide +kernel
theorem ok_rrt_7 : partialZone red red true true true true = true := by decide +kernel

theorem ok_rrt : zone red red true = true := by
  apply zone_of
  intro a b c
  cases a <;> cases b <;> cases c
  · exact ok_rrt_0
  · exact ok_rrt_1
  · exact ok_rrt_2
  · exact ok_rrt_3
  · exact ok_rrt_4
  · exact ok_rrt_5
  · exact ok_rrt_6
  · exact ok_rrt_7

theorem ok_rbf_0 : partialZone red blue false false false false = true := by decide +kernel
theorem ok_rbf_1 : partialZone red blue false false false true = true := by decide +kernel
theorem ok_rbf_2 : partialZone red blue false false true false = true := by decide +kernel
theorem ok_rbf_3 : partialZone red blue false false true true = true := by decide +kernel
theorem ok_rbf_4 : partialZone red blue false true false false = true := by decide +kernel
theorem ok_rbf_5 : partialZone red blue false true false true = true := by decide +kernel
theorem ok_rbf_6 : partialZone red blue false true true false = true := by decide +kernel
theorem ok_rbf_7 : partialZone red blue false true true true = true := by decide +kernel

theorem ok_rbf : zone red blue false = true := by
  apply zone_of
  intro a b c
  cases a <;> cases b <;> cases c
  · exact ok_rbf_0
  · exact ok_rbf_1
  · exact ok_rbf_2
  · exact ok_rbf_3
  · exact ok_rbf_4
  · exact ok_rbf_5
  · exact ok_rbf_6
  · exact ok_rbf_7

theorem ok_rbt_0 : partialZone red blue true false false false = true := by decide +kernel
theorem ok_rbt_1 : partialZone red blue true false false true = true := by decide +kernel
theorem ok_rbt_2 : partialZone red blue true false true false = true := by decide +kernel
theorem ok_rbt_3 : partialZone red blue true false true true = true := by decide +kernel
theorem ok_rbt_4 : partialZone red blue true true false false = true := by decide +kernel
theorem ok_rbt_5 : partialZone red blue true true false true = true := by decide +kernel
theorem ok_rbt_6 : partialZone red blue true true true false = true := by decide +kernel
theorem ok_rbt_7 : partialZone red blue true true true true = true := by decide +kernel

theorem ok_rbt : zone red blue true = true := by
  apply zone_of
  intro a b c
  cases a <;> cases b <;> cases c
  · exact ok_rbt_0
  · exact ok_rbt_1
  · exact ok_rbt_2
  · exact ok_rbt_3
  · exact ok_rbt_4
  · exact ok_rbt_5
  · exact ok_rbt_6
  · exact ok_rbt_7

theorem ok_bgf_0 : partialZone blue grey false false false false = true := by decide +kernel
theorem ok_bgf_1 : partialZone blue grey false false false true = true := by decide +kernel
theorem ok_bgf_2 : partialZone blue grey false false true false = true := by decide +kernel
theorem ok_bgf_3 : partialZone blue grey false false true true = true := by decide +kernel
theorem ok_bgf_4 : partialZone blue grey false true false false = true := by decide +kernel
theorem ok_bgf_5 : partialZone blue grey false true false true = true := by decide +kernel
theorem ok_bgf_6 : partialZone blue grey false true true false = true := by decide +kernel
theorem ok_bgf_7 : partialZone blue grey false true true true = true := by decide +kernel

theorem ok_bgf : zone blue grey false = true := by
  apply zone_of
  intro a b c
  cases a <;> cases b <;> cases c
  · exact ok_bgf_0
  · exact ok_bgf_1
  · exact ok_bgf_2
  · exact ok_bgf_3
  · exact ok_bgf_4
  · exact ok_bgf_5
  · exact ok_bgf_6
  · exact ok_bgf_7

theorem ok_bgt_0 : partialZone blue grey true false false false = true := by decide +kernel
theorem ok_bgt_1 : partialZone blue grey true false false true = true := by decide +kernel
theorem ok_bgt_2 : partialZone blue grey true false true false = true := by decide +kernel
theorem ok_bgt_3 : partialZone blue grey true false true true = true := by decide +kernel
theorem ok_bgt_4 : partialZone blue grey true true false false = true := by decide +kernel
theorem ok_bgt_5 : partialZone blue grey true true false true = true := by decide +kernel
theorem ok_bgt_6 : partialZone blue grey true true true false = true := by decide +kernel
theorem ok_bgt_7 : partialZone blue grey true true true true = true := by decide +kernel

theorem ok_bgt : zone blue grey true = true := by
  apply zone_of
  intro a b c
  cases a <;> cases b <;> cases c
  · exact ok_bgt_0
  · exact ok_bgt_1
  · exact ok_bgt_2
  · exact ok_bgt_3
  · exact ok_bgt_4
  · exact ok_bgt_5
  · exact ok_bgt_6
  · exact ok_bgt_7

theorem ok_brf_0 : partialZone blue red false false false false = true := by decide +kernel
theorem ok_brf_1 : partialZone blue red false false false true = true := by decide +kernel
theorem ok_brf_2 : partialZone blue red false false true false = true := by decide +kernel
theorem ok_brf_3 : partialZone blue red false false true true = true := by decide +kernel
theorem ok_brf_4 : partialZone blue red false true false false = true := by decide +kernel
theorem ok_brf_5 : partialZone blue red false true false true = true := by decide +kernel
theorem ok_brf_6 : partialZone blue red false true true false = true := by decide +kernel
theorem ok_brf_7 : partialZone blue red false true true true = true := by decide +kernel

theorem ok_brf : zone blue red false = true := by
  apply zone_of
  intro a b c
  cases a <;> cases b <;> cases c
  · exact ok_brf_0
  · exact ok_brf_1
  · exact ok_brf_2
  · exact ok_brf_3
  · exact ok_brf_4
  · exact ok_brf_5
  · exact ok_brf_6
  · exact ok_brf_7

theorem ok_brt_0 : partialZone blue red true false false false = true := by decide +kernel
theorem ok_brt_1 : partialZone blue red true false false true = true := by decide +kernel
theorem ok_brt_2 : partialZone blue red true false true false = true := by decide +kernel
theorem ok_brt_3 : partialZone blue red true false true true = true := by decide +kernel
theorem ok_brt_4 : partialZone blue red true true false false = true := by decide +kernel
theorem ok_brt_5 : partialZone blue red true true false true = true := by decide +kernel
theorem ok_brt_6 : partialZone blue red true true true false = true := by decide +kernel
theorem ok_brt_7 : partialZone blue red true true true true = true := by decide +kernel

theorem ok_brt : zone blue red true = true := by
  apply zone_of
  intro a b c
  cases a <;> cases b <;> cases c
  · exact ok_brt_0
  · exact ok_brt_1
  · exact ok_brt_2
  · exact ok_brt_3
  · exact ok_brt_4
  · exact ok_brt_5
  · exact ok_brt_6
  · exact ok_brt_7

theorem ok_bbf_0 : partialZone blue blue false false false false = true := by decide +kernel
theorem ok_bbf_1 : partialZone blue blue false false false true = true := by decide +kernel
theorem ok_bbf_2 : partialZone blue blue false false true false = true := by decide +kernel
theorem ok_bbf_3 : partialZone blue blue false false true true = true := by decide +kernel
theorem ok_bbf_4 : partialZone blue blue false true false false = true := by decide +kernel
theorem ok_bbf_5 : partialZone blue blue false true false true = true := by decide +kernel
theorem ok_bbf_6 : partialZone blue blue false true true false = true := by decide +kernel
theorem ok_bbf_7 : partialZone blue blue false true true true = true := by decide +kernel

theorem ok_bbf : zone blue blue false = true := by
  apply zone_of
  intro a b c
  cases a <;> cases b <;> cases c
  · exact ok_bbf_0
  · exact ok_bbf_1
  · exact ok_bbf_2
  · exact ok_bbf_3
  · exact ok_bbf_4
  · exact ok_bbf_5
  · exact ok_bbf_6
  · exact ok_bbf_7

theorem ok_bbt_0 : partialZone blue blue true false false false = true := by decide +kernel
theorem ok_bbt_1 : partialZone blue blue true false false true = true := by decide +kernel
theorem ok_bbt_2 : partialZone blue blue true false true false = true := by decide +kernel
theorem ok_bbt_3 : partialZone blue blue true false true true = true := by decide +kernel
theorem ok_bbt_4 : partialZone blue blue true true false false = true := by decide +kernel
theorem ok_bbt_5 : partialZone blue blue true true false true = true := by decide +kernel
theorem ok_bbt_6 : partialZone blue blue true true true false = true := by decide +kernel
theorem ok_bbt_7 : partialZone blue blue true true true true = true := by decide +kernel

theorem ok_bbt : zone blue blue true = true := by
  apply zone_of
  intro a b c
  cases a <;> cases b <;> cases c
  · exact ok_bbt_0
  · exact ok_bbt_1
  · exact ok_bbt_2
  · exact ok_bbt_3
  · exact ok_bbt_4
  · exact ok_bbt_5
  · exact ok_bbt_6
  · exact ok_bbt_7

theorem checked (x y : Tone) (e : Bool) (p q : Wing) : fits x y e p q := by
  have h : zone x y e = true := by
    cases x <;> cases y <;> cases e
    · exact ok_ggf
    · exact ok_ggt
    · exact ok_grf
    · exact ok_grt
    · exact ok_gbf
    · exact ok_gbt
    · exact ok_rgf
    · exact ok_rgt
    · exact ok_rrf
    · exact ok_rrt
    · exact ok_rbf
    · exact ok_rbt
    · exact ok_bgf
    · exact ok_bgt
    · exact ok_brf
    · exact ok_brt
    · exact ok_bbf
    · exact ok_bbt
  exact getW (getW h p) q

theorem cell_eq (x y : Tone) (e : Bool) (p q : Wing) :
    (cell x y e p q:ℤ) = 18000000000 + term x y e p q + term y x e p.rev q.rev := by
  exact of_decide_eq_true (Bool.and_eq_true_iff.mp (checked x y e p q)).1

theorem lower (x y : Tone) (e : Bool) (p q : Wing) (h : e → live x) :
    0 ≤ term x y e p q + fee x y := by
  have k := (Bool.and_eq_true_iff.mp (checked x y e p q)).2
  have off : (e && !live x) = false := by cases e <;> simp_all
  simpa [off] using k

theorem cell_rev (x y : Tone) (e : Bool) (p q : Wing) :
    cell y x e p.rev q.rev = cell x y e p q := by
  apply Int.ofNat_inj.mp
  rw [cell_eq,cell_eq,Wing.rev_rev,Wing.rev_rev]
  omega

theorem cell_comm (x y : Tone) (e : Bool) (p q : Wing) :
    cell x y e q p = cell x y e p q := by
  apply Int.ofNat_inj.mp
  rw [cell_eq,cell_eq]
  unfold term
  rw [base_comm x e q p,base_comm y e q.rev p.rev,
      dot_comm (vec x y e q),dot_comm (vec y x e q.rev)]

#print axioms CubeSquare.Incidence.checked
#print axioms CubeSquare.Incidence.cell_eq
#print axioms CubeSquare.Incidence.lower
end
end CubeSquare.Incidence
