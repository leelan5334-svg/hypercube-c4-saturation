import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Independent scalar checks on the saturation argument. This file assumes
the eight affine bounds, and does not import the enumeration programs. -/
namespace SharperEnvelope

private theorem part (f t z A B : ℝ) (ht : t < 1) (hb : 0 < B)
    (disc : (B + A - 1/2)^2 ≤ 4*B*A)
    (line : A-B*t + t*(2607589624017735627/1000000000000000000 + 227/50*f) ≤ z) :
    t*(2607589624017735627/1000000000000000000 + 227/50*f) - t/(2*(1-t)) ≤ z := by
  have poly : 0 ≤ (A-B*t)*(1-t)+t/2 := by
    apply nonneg_of_mul_nonneg_left _ (show 0 < 4*B by positivity)
    linarith only [sq_nonneg (2*B*t - (B+A-1/2)),disc]
  have d : 0 < 2*(1-t) := by linarith only [ht]
  have w : t*(2607589624017735627/1000000000000000000 + 227/50*f)-z ≤ t/(2*(1-t)) := by
    apply (le_div_iff₀ d).mpr
    linarith only [poly,mul_nonneg (sub_nonneg.mpr line) (sub_nonneg.mpr ht.le)]
  linarith only [w]

set_option maxHeartbeats 2500000 in
theorem envelope (f t z : ℝ) (hf : 0 ≤ f) (hf' : f ≤ 1) (ht : t < 1)
    (h1 : 82397406579060/100000000000000 + 254240000000000/100000000000000*f ≤ z)
    (h2 : 82376824162883/100000000000000 + 258780000000000/100000000000000*f ≤ z)
    (h3 : 82177102388670/100000000000000 + 267860000000000/100000000000000*f ≤ z)
    (h4 : 81067863859749/100000000000000 + 276940000000000/100000000000000*f ≤ z)
    (h5 : 79723134825095/100000000000000 + 283750000000000/100000000000000*f ≤ z)
    (h6 : 78050197827584/100000000000000 + 290560000000000/100000000000000*f ≤ z)
    (h7 : 75314444233005/100000000000000 + 299640000000000/100000000000000*f ≤ z)
    (h8 : 63284508933087/100000000000000 + 326880000000000/100000000000000*f ≤ z) :
    t*(4107589624017735627/1000000000000000000 - 3*(1/2) + (2*(38/25)+3*(1/2))*f) - t/(2*(1-t)) ≤ z := by
  have convert : 4107589624017735627/1000000000000000000 - 3*(1/2) + (2*(38/25)+3*(1/2))*f =
      2607589624017735627/1000000000000000000 + 227/50*f := by ring
  rw [convert]
  by_cases e1 : t ≤ 14/25
  · refine part f t z (4119870328953/5000000000000) (2607589624017735627/1000000000000000000) ht (by norm_num) (by norm_num) ?_
    linarith only [h1,mul_nonneg (sub_nonneg.mpr e1) hf]
  have p1 : (14/25:ℝ) ≤ t := (lt_of_not_ge e1).le
  by_cases e2 : t ≤ 57/100
  · refine part f t z (20887505471243/25000000000000) (2628172040194735627/1000000000000000000) ht (by norm_num) (by norm_num) ?_
    linarith only [mul_nonneg (sub_nonneg.mpr e2) (sub_nonneg.mpr h1),
      mul_nonneg (sub_nonneg.mpr p1) (sub_nonneg.mpr h2)]
  have p2 : (57/100:ℝ) ≤ t := (lt_of_not_ge e2).le
  by_cases e3 : t ≤ 59/100
  · refine part f t z (176137789455907/200000000000000) (2707450511124235627/1000000000000000000) ht (by norm_num) (by norm_num) ?_
    linarith only [mul_nonneg (sub_nonneg.mpr e3) (sub_nonneg.mpr h2),
      mul_nonneg (sub_nonneg.mpr p2) (sub_nonneg.mpr h3)]
  have p3 : (59/100:ℝ) ≤ t := (lt_of_not_ge e3).le
  by_cases e4 : t ≤ 61/100
  · refine part f t z (229799277983679/200000000000000) (3162208888478235627/1000000000000000000) ht (by norm_num) (by norm_num) ?_
    linarith only [mul_nonneg (sub_nonneg.mpr e4) (sub_nonneg.mpr h3),
      mul_nonneg (sub_nonneg.mpr p3) (sub_nonneg.mpr h4)]
  have p4 : (61/100:ℝ) ≤ t := (lt_of_not_ge e4).le
  by_cases e5 : t ≤ 5/8
  · refine part f t z (81452106761407/60000000000000) (10512226941361206881/3000000000000000000) ht (by norm_num) (by norm_num) ?_
    linarith only [mul_nonneg (sub_nonneg.mpr e5) (sub_nonneg.mpr h4),
      mul_nonneg (sub_nonneg.mpr p4) (sub_nonneg.mpr h5)]
  have p5 : (5/8:ℝ) ≤ t := (lt_of_not_ge e5).le
  by_cases e6 : t ≤ 16/25
  · refine part f t z (233482567273/156250000000) (3722880955691735627/1000000000000000000) ht (by norm_num) (by norm_num) ?_
    linarith only [mul_nonneg (sub_nonneg.mpr e6) (sub_nonneg.mpr h5),
      mul_nonneg (sub_nonneg.mpr p5) (sub_nonneg.mpr h6)]
  have p6 : (16/25:ℝ) ≤ t := (lt_of_not_ge e6).le
  by_cases e7 : t ≤ 33/50
  · refine part f t z (5174822276691/3125000000000) (3975466421307235627/1000000000000000000) ht (by norm_num) (by norm_num) ?_
    linarith only [mul_nonneg (sub_nonneg.mpr e7) (sub_nonneg.mpr h6),
      mul_nonneg (sub_nonneg.mpr p6) (sub_nonneg.mpr h7)]
  have p7 : (33/50:ℝ) ≤ t := (lt_of_not_ge e7).le
  by_cases e8 : t ≤ 18/25
  · refine part f t z (207643732532103/100000000000000) (4612578840670735627/1000000000000000000) ht (by norm_num) (by norm_num) ?_
    linarith only [mul_nonneg (sub_nonneg.mpr e8) (sub_nonneg.mpr h7),
      mul_nonneg (sub_nonneg.mpr p7) (sub_nonneg.mpr h8)]
  have p8 : (18/25:ℝ) ≤ t := (lt_of_not_ge e8).le
  refine part f t z (390164508933087/100000000000000) (7147589624017735627/1000000000000000000) ht (by norm_num) (by norm_num) ?_
  linarith only [h8,mul_nonneg (sub_nonneg.mpr p8) (sub_nonneg.mpr hf')]

theorem combine (d m n s pR pB sR sB eR eB loss extra C : ℝ)
    (cut : loss = d*n-s) (split : sR+sB=s)
    (bs : sB ≤ d*eB) (ps : pB ≤ m)
    (cr : pR ≤ 2*eR) (cb : 3*eB ≤ pB)
    (nn : eR+eB ≤ n) (d0 : 1 ≤ d) (r0 : 0 ≤ pR)
    (rem : loss ≤ C*m)
    (localSum : (4107589624017735627/1000000000000000000)*s ≤
      (1+extra)*(d-1)*m + (38/25)*((d-1)*pR - 2*sR) +
      (1/2)*(3*sB-(d-1)*pB)) :
    (4107589624017735627/1000000000000000000)*d*n ≤ ((1+extra)*(d-1)+1/2+(4107589624017735627/1000000000000000000+2*(38/25))*C)*m := by
  have dn : 0 ≤ d := by linarith only [d0]
  have red : (d-1)*pR-2*sR ≤ 2*loss := by
    linarith only [bs,split,cut,r0,mul_le_mul_of_nonneg_left nn dn,mul_le_mul_of_nonneg_left cr dn]
  have blue : 3*sB-(d-1)*pB ≤ m := by
    linarith only [bs,ps,mul_le_mul_of_nonneg_left cb dn]
  linarith only [red,blue,localSum,cut,rem]

set_option maxHeartbeats 2500000 in
theorem obstruction : ∃ f t z : ℝ,
    0 ≤ f ∧ f ≤ 1 ∧ 0 < t ∧ t < 1 ∧
    82397406579060/100000000000000 + 254240000000000/100000000000000*f ≤ z ∧
    82376824162883/100000000000000 + 258780000000000/100000000000000*f ≤ z ∧
    82177102388670/100000000000000 + 267860000000000/100000000000000*f ≤ z ∧
    81067863859749/100000000000000 + 276940000000000/100000000000000*f ≤ z ∧
    79723134825095/100000000000000 + 283750000000000/100000000000000*f ≤ z ∧
    78050197827584/100000000000000 + 290560000000000/100000000000000*f ≤ z ∧
    75314444233005/100000000000000 + 299640000000000/100000000000000*f ≤ z ∧
    63284508933087/100000000000000 + 326880000000000/100000000000000*f ≤ z ∧
    z < t*(1026897406004433907/250000000000000000 - 3*(1/2) + (2*(38/25)+3*(1/2))*f) - t/(2*(1-t)) := by
  refine ⟨20582416177/4540000000000, 112765534893403/200000000000000, 20887505471243/25000000000000, ?_⟩
  norm_num
end SharperEnvelope

#print axioms SharperEnvelope.envelope
#print axioms SharperEnvelope.obstruction
#print axioms SharperEnvelope.combine
