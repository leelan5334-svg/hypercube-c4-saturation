import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Independent scalar checks on the saturation argument. This file assumes
the eight affine bounds, and does not import the enumeration programs. -/
namespace CubeAudit

private theorem part (f t z A B : ℝ) (ht : t < 1) (hb : 0 < B)
    (disc : (B + A - 1/2)^2 ≤ 4*B*A)
    (line : A-B*t + t*(130379/50000 + 227/50*f) ≤ z) :
    t*(130379/50000 + 227/50*f) - t/(2*(1-t)) ≤ z := by
  have poly : 0 ≤ (A-B*t)*(1-t)+t/2 := by
    apply nonneg_of_mul_nonneg_left _ (show 0 < 4*B by positivity)
    linarith only [sq_nonneg (2*B*t - (B+A-1/2)),disc]
  have d : 0 < 2*(1-t) := by linarith only [ht]
  have w : t*(130379/50000 + 227/50*f)-z ≤ t/(2*(1-t)) := by
    apply (le_div_iff₀ d).mpr
    linarith only [poly,mul_nonneg (sub_nonneg.mpr line) (sub_nonneg.mpr ht.le)]
  linarith only [w]

set_option maxHeartbeats 800000 in
theorem envelope (f t z : ℝ) (hf : 0 ≤ f) (hf' : f ≤ 1) (ht : t < 1)
    (h1 : 82397406579060/100000000000000 + 254240000000000/100000000000000*f ≤ z)
    (h2 : 82376824162883/100000000000000 + 258780000000000/100000000000000*f ≤ z)
    (h3 : 82177102388670/100000000000000 + 267860000000000/100000000000000*f ≤ z)
    (h4 : 81067863859749/100000000000000 + 276940000000000/100000000000000*f ≤ z)
    (h5 : 79723134825095/100000000000000 + 283750000000000/100000000000000*f ≤ z)
    (h6 : 78050197827584/100000000000000 + 290560000000000/100000000000000*f ≤ z)
    (h7 : 75314444233005/100000000000000 + 299640000000000/100000000000000*f ≤ z)
    (h8 : 63284508933087/100000000000000 + 326880000000000/100000000000000*f ≤ z) :
    t*(205379/50000 - 3*(1/2) + (2*(38/25)+3*(1/2))*f) - t/(2*(1-t)) ≤ z := by
  have convert : 205379/50000 - 3*(1/2) + (2*(38/25)+3*(1/2))*f =
      130379/50000 + 227/50*f := by ring
  rw [convert]
  by_cases e1 : t ≤ 14/25
  · refine part f t z (4119870328953/5000000000000) (130379/50000) ht (by norm_num) (by norm_num) ?_
    linarith only [h1,mul_nonneg (sub_nonneg.mpr e1) hf]
  have p1 : (14/25:ℝ) ≤ t := (lt_of_not_ge e1).le
  by_cases e2 : t ≤ 57/100
  · refine part f t z (20887505471243/25000000000000) (2628162416177/1000000000000) ht (by norm_num) (by norm_num) ?_
    linarith only [mul_nonneg (sub_nonneg.mpr e2) (sub_nonneg.mpr h1),
      mul_nonneg (sub_nonneg.mpr p1) (sub_nonneg.mpr h2)]
  have p2 : (57/100:ℝ) ≤ t := (lt_of_not_ge e2).le
  by_cases e3 : t ≤ 59/100
  · refine part f t z (176137789455907/200000000000000) (5414881774213/2000000000000) ht (by norm_num) (by norm_num) ?_
    linarith only [mul_nonneg (sub_nonneg.mpr e3) (sub_nonneg.mpr h2),
      mul_nonneg (sub_nonneg.mpr p2) (sub_nonneg.mpr h3)]
  have p3 : (59/100:ℝ) ≤ t := (lt_of_not_ge e3).le
  by_cases e4 : t ≤ 61/100
  · refine part f t z (229799277983679/200000000000000) (6324398528921/2000000000000) ht (by norm_num) (by norm_num) ?_
    linarith only [mul_nonneg (sub_nonneg.mpr e4) (sub_nonneg.mpr h3),
      mul_nonneg (sub_nonneg.mpr p3) (sub_nonneg.mpr h4)]
  have p4 : (61/100:ℝ) ≤ t := (lt_of_not_ge e4).le
  by_cases e5 : t ≤ 5/8
  · refine part f t z (81452106761407/60000000000000) (2628049517327/750000000000) ht (by norm_num) (by norm_num) ?_
    linarith only [mul_nonneg (sub_nonneg.mpr e5) (sub_nonneg.mpr h4),
      mul_nonneg (sub_nonneg.mpr p4) (sub_nonneg.mpr h5)]
  have p5 : (5/8:ℝ) ≤ t := (lt_of_not_ge e5).le
  by_cases e6 : t ≤ 16/25
  · refine part f t z (233482567273/156250000000) (1861435665837/500000000000) ht (by norm_num) (by norm_num) ?_
    linarith only [mul_nonneg (sub_nonneg.mpr e6) (sub_nonneg.mpr h5),
      mul_nonneg (sub_nonneg.mpr p5) (sub_nonneg.mpr h6)]
  have p6 : (16/25:ℝ) ≤ t := (lt_of_not_ge e6).le
  by_cases e7 : t ≤ 33/50
  · refine part f t z (5174822276691/3125000000000) (7950913594579/2000000000000) ht (by norm_num) (by norm_num) ?_
    linarith only [mul_nonneg (sub_nonneg.mpr e7) (sub_nonneg.mpr h6),
      mul_nonneg (sub_nonneg.mpr p6) (sub_nonneg.mpr h7)]
  have p7 : (33/50:ℝ) ≤ t := (lt_of_not_ge e7).le
  by_cases e8 : t ≤ 18/25
  · refine part f t z (207643732532103/100000000000000) (4612569216653/1000000000000) ht (by norm_num) (by norm_num) ?_
    linarith only [mul_nonneg (sub_nonneg.mpr e8) (sub_nonneg.mpr h7),
      mul_nonneg (sub_nonneg.mpr p7) (sub_nonneg.mpr h8)]
  have p8 : (18/25:ℝ) ≤ t := (lt_of_not_ge e8).le
  refine part f t z (390164508933087/100000000000000) (357379/50000) ht (by norm_num) (by norm_num) ?_
  linarith only [h8,mul_nonneg (sub_nonneg.mpr p8) (sub_nonneg.mpr hf')]

theorem combine (d m n s pR pB sR sB eR eB loss extra C : ℝ)
    (cut : loss = d*n-s) (split : sR+sB=s)
    (bs : sB ≤ d*eB) (ps : pB ≤ m)
    (cr : pR ≤ 2*eR) (cb : 3*eB ≤ pB)
    (nn : eR+eB ≤ n) (d0 : 1 ≤ d) (r0 : 0 ≤ pR)
    (rem : loss ≤ C*m)
    (localSum : (205379/50000)*s ≤
      (1+extra)*(d-1)*m + (38/25)*((d-1)*pR - 2*sR) +
      (1/2)*(3*sB-(d-1)*pB)) :
    (205379/50000)*d*n ≤ ((1+extra)*(d-1)+1/2+(205379/50000+2*(38/25))*C)*m := by
  have dn : 0 ≤ d := by linarith only [d0]
  have red : (d-1)*pR-2*sR ≤ 2*loss := by
    linarith only [bs,split,cut,r0,mul_le_mul_of_nonneg_left nn dn,mul_le_mul_of_nonneg_left cr dn]
  have blue : 3*sB-(d-1)*pB ≤ m := by
    linarith only [bs,ps,mul_le_mul_of_nonneg_left cb dn]
  linarith only [red,blue,localSum,cut,rem]

theorem raw_point (d p q : ℝ) (pd : 0 ≤ p) (qd : 0 ≤ q)
    (hd : 55 ≤ p+q) (sum : p+q ≤ d) :
    (997/100)*d - (29/5)*q + (578/5)*p*q/d ≤
      49*(p+q/2) + max (d*(p+q) - 2*(29/5)*p*q) 0 / 2 := by
  have pos : 0 < d := by linarith
  have u : 0 < p+q := by linarith
  let z := d*(p+q) - 2*(29/5)*p*q
  let w := max z 0
  have geom : 0 ≤ (49*(p+q/2) - (997/100)*(p+q)+(29/5)*q)*(p+q) -
      2*(29/5)*(997/100)*p*q := by
    linarith only [sq_nonneg (231304*p-96952*(p+q)),sq_nonneg (p+q)]
  have zle : (997/100)*(d-(p+q))*z ≤ (p+q)*d*w/2 := by
    have w0 : 0 ≤ w := le_max_right _ _
    have head : (997/100)*(d-(p+q)) ≤ (p+q)*d/2 := by
      linarith only [mul_le_mul_of_nonneg_right hd pos.le,pd,qd,pos]
    have l : 0 ≤ (997/100)*(d-(p+q)) :=
      mul_nonneg (by norm_num) (sub_nonneg.mpr sum)
    linarith only [mul_le_mul_of_nonneg_left (show z ≤ w from le_max_left _ _) l,
      mul_le_mul_of_nonneg_right head w0]
  have zle' : (997/100)*(d-(p+q))*(d*(p+q) - 2*(29/5)*p*q) ≤
      (p+q)*d*max (d*(p+q) - 2*(29/5)*p*q) 0 / 2 := zle
  rw [← le_sub_iff_add_le',div_le_iff₀ pos]
  apply le_of_mul_le_mul_left _ u
  linarith only [zle',mul_nonneg pos.le geom,mul_nonneg u.le (mul_nonneg pd qd)]

#print axioms CubeAudit.envelope
#print axioms CubeAudit.combine
#print axioms CubeAudit.raw_point

theorem from_three_face_sum (r A n e s b z : ℝ) (hr : 2 < r) (he : 0 < e)
    (localSum : -(6*r*(r-1)*n) ≤ 3/2*(r*(r-1)*(r-2)/6)*A -
        ((r-1)*(r-2)/2)*(b*e+z/2*s)) :
    b+z*(s/(2*e)) ≤ (A+24*n/(r-2))*r/(2*e) := by
  have r2 : 0 < r-2 := by linarith
  have r1 : 0 < r-1 := by linarith
  field_simp
  apply le_of_mul_le_mul_left _ r1
  linarith only [localSum]

theorem sampling_error (u m : ℝ) (hu : 2 ≤ u) (hm : 256*u^2 ≤ m) :
    1/u+(205379/50000 + 2*(38/25))*((24*u+2)/m + 1/(m-1)) +
      2*(205379/50000+2*(38/25))/u ≤ 17/u := by
  have h0 : 0 < u := by linarith
  have u2 : 2*u ≤ u^2 := by nlinarith only [mul_le_mul_of_nonneg_left hu h0.le]
  have h1 : 0 < m-1 := by linarith
  have h2 : 0 < m := by linarith
  have part1 : (24*u+2)/m ≤ (1/10)/u := by
    rw [div_le_div_iff₀ h2 h0]
    linarith only [u2,hm,h0]
  have part2 : 1/(m-1) ≤ (1/100)/u := by
    rw [div_le_div_iff₀ h1 h0]
    linarith only [u2,hm,hu]
  have v : 0 < 1/u := by positivity
  have ee : (1:ℝ)/10/u = (1/10)*(1/u) := by ring
  have ee' : (1:ℝ)/100/u = (1/100)*(1/u) := by ring
  rw [ee] at part1
  rw [ee'] at part2
  rw [show (2*(205379/50000+2*(38/25)))/u = 2*(205379/50000+2*(38/25))*(1/u) by ring,
      show 17/u = 17*(1/u) by ring]
  linarith only [part1,part2,v]

theorem quantitative (d n m u C extra : ℝ) (hd : 1 ≤ d) (hn : 0 < n) (hm : 0 ≤ m)
    (hu : 2 ≤ u) (big : 2*u*(1+C) ≤ d) (slack : extra ≤ 17/u)
    (master : (205379/50000)*d*n ≤ ((1+extra)*(d-1)+1/2+
      (205379/50000+2*(38/25))*(4*(1/u)*d+2+2*C))*m) :
    (205379/50000)*u/(u+53) ≤ m/n := by
  have du : 0 < u := by linarith
  have dp : 0 < d := by linarith
  have w : extra*u ≤ 17 := (le_div_iff₀ du).mp slack
  have base : ((1+extra)*(d-1)+1/2+
      (205379/50000+2*(38/25))*(4*(1/u)*d+2+2*C))*u ≤ (u+53)*d := by
    have e := mul_le_mul_of_nonneg_right w (show 0 ≤ d-1 by linarith)
    have k : 4*(1/u)*d*u = 4*d := by field_simp
    linarith only [e,k,big,hu,hd]
  rw [div_le_div_iff₀ (by linarith : 0 < u+53) hn]
  apply le_of_mul_le_mul_left _ dp
  linarith only [mul_le_mul_of_nonneg_right master du.le,
     mul_le_mul_of_nonneg_right base hm]

theorem finite_finish (d n m j h q R e s s' z : ℝ)
    (hd : 1300 ≤ d) (hh : 0 ≤ h)
    (hr : 0 ≤ R) (he : 0 ≤ e) (served : s' ≤ s) (nons : s ≤ d*n)
    (lost : d*n-s ≤ (2*(d/24)+1)*R+2*d*h-q)
    (partition : j=m-R/2-e)
    (marked : (12223315854421/3000000000000)*d*n ≤ (d+5.92)*j +
      (12223315854421/3000000000000+2*0.817)*(d*n-s') - 2*0.817*d*h)
    (saved : z/2 ≤ d*e-5.8*(s-s'))
    (localEstimate : 9.97*d*h - 5.8*q + 115.6*s/d ≤ 49*m+z/2) :
    ((12223315854421/3000000000000)*d+115.6)*n ≤ (d+54.92)*m := by
  have dp : 0 < d := by linarith
  have c : 12223315854421/3000000000000 + 2*(0.817:ℝ) + 115.6/d ≤ 5.8 := by
    rw [← le_sub_iff_add_le',div_le_iff₀ dp]
    linarith
  have d0 : 0 ≤ d*n-s := by linarith
  have d1 : 0 ≤ s-s' := by linarith
  have c1 : (12223315854421/3000000000000:ℝ) + 2*0.817 ≤ 5.8 := by norm_num
  have cut : 5.8*(2*(d/24)+1) ≤ d/2 := by linarith
  have split : 115.6/d*(d*n-s)+115.6*s/d=115.6*n := by field_simp; ring
  linarith only [marked,lost,saved,localEstimate,split,partition,
    mul_le_mul_of_nonneg_right c d0,mul_le_mul_of_nonneg_right c1 d1,
    mul_le_mul_of_nonneg_right cut hr,mul_nonneg dp.le hh,hr,he,
    congrArg (fun x => d*x) partition]

theorem thresholds (d m n : ℝ) (hn : 0 ≤ n)
    (bound : ((12223315854421/3000000000000)*d+115.6)*n ≤ (d+54.92)*m) :
    (1399 ≤ d → 4*n ≤ m) ∧ (4372 ≤ d → 4.05*n ≤ m) ∧ (24315 ≤ d → 4.07*n ≤ m) := by
  refine ⟨?_,?_,?_⟩ <;> intro h <;>
    apply le_of_mul_le_mul_left _ (show 0 < d+54.92 by linarith) <;>
    linarith only [bound,hn,mul_le_mul_of_nonneg_right h hn]

#print axioms CubeAudit.from_three_face_sum
#print axioms CubeAudit.sampling_error
#print axioms CubeAudit.quantitative
#print axioms CubeAudit.finite_finish
#print axioms CubeAudit.thresholds
end CubeAudit
