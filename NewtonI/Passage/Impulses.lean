import NewtonI.Passage.Clocks

open MeasureTheory Set Filter Function
open scoped Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Passage
open NewtonI Pair Transfer
noncomputable section
set_option maxHeartbeats 900000

namespace Side
variable {P : Arc} (J : Side P) {x d : ℝ}

lemma tail_linear (hd : 0 < d) (hl : d ≤ J.l) :
    (∫ x in d..J.l, P.i (J.t x)) ≤ (120^2*P.m/P.Q^2)/d :=
  Integrate.inverse_two (J.c P.ci) hd hl
    (div_nonneg (mul_nonneg (by positivity) P.mm.le) (sq_nonneg _))
    fun _ hx => J.linear_i (Icc_subset_Icc_left hd.le hx) (hd.trans_le hx.1)

lemma tail_parab (hd : 0 < d) (hl : d ≤ J.l) :
    (∫ x in d..J.l, P.i (J.t x)) ≤ 675*(P.S*d^((-1:ℝ)/3)) := by
  have he := Integrate.power (J.c P.ci) hd hl
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 225) P.SS.le) (show -(4:ℝ)/3 < -1 by norm_num)
    fun _ hx => J.parab_i (Icc_subset_Icc_left hd.le hx) (hd.trans_le hx.1)
  rw [show -(4:ℝ)/3+1 = -1/3 by norm_num] at he
  exact he.trans_eq (by ring)

lemma impulse_linear : (∫ x in (0:ℝ)..J.l, P.i (J.t x)) ≤ 14401*P.Q*P.θ := by
  have hm := P.mm
  have hp := P.pp
  have hq := P.QQ
  have hh := P.h_pos
  have he := Integrate.const (J.c P.ci) J.nn hh.le
    (show 0 ≤ P.m/P.p^2 by positivity) (show 0 ≤ (120^2*P.m/P.Q^2)/P.h by positivity)
    (fun _ hx _ => J.flat_i hx) (J.tail_linear hh)
  have hi : (120^2*P.m/P.Q^2)/P.h = 14400*P.Q*P.θ := by
    unfold Arc.h Arc.θ
    field_simp
    ring
  rw [P.linear_eq,hi] at he
  linarith

lemma impulse_parab : (∫ x in (0:ℝ)..J.l, P.i (J.t x)) ≤ 676*P.Q*Real.sqrt P.θ := by
  have hm := P.mm
  have hp := P.pp
  have hs := P.SS
  have hc := P.peri_pos
  have he := Integrate.const (J.c P.ci) J.nn hc.le
    (show 0 ≤ P.m/P.p^2 by positivity) (show 0 ≤ 675*(P.S*P.peri^((-1:ℝ)/3)) by positivity)
    (fun _ hx _ => J.flat_i hx) (J.tail_parab hc)
  rw [P.flat_eq,P.peri_eq] at he
  linarith

lemma tail_D (hd : 0 < d) (hl : d ≤ J.l) :
    (∫ x in d..J.l, P.D (J.t x)) ≤ (120^3*P.m/P.Q^3)/(2*d^2) :=
  Integrate.inverse_three (J.c P.cD) hd hl
    (div_nonneg (mul_nonneg (by positivity) P.mm.le) (pow_pos P.QQ _).le)
    fun _ hx => J.linear_D (Icc_subset_Icc_left hd.le hx) (hd.trans_le hx.1)

lemma mass_D : (∫ x in (0:ℝ)..J.l, P.D (J.t x)) ≤ 864001*P.Q*P.A := by
  have hm := P.mm
  have hp := P.pp
  have hq := P.QQ
  have hh := P.h_pos
  have he := Integrate.const (J.c P.cD) J.nn hh.le
    (show 0 ≤ P.m/P.p^3 by positivity) (show 0 ≤ (120^3*P.m/P.Q^3)/(2*P.h^2) by positivity)
    (fun _ hx _ => J.flat_D hx) (J.tail_D hh)
  apply he.trans_eq
  unfold Arc.h Arc.A
  field_simp
  ring

end Side

end
end NewtonI.Passage
