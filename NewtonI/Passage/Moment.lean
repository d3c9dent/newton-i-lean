import NewtonI.Passage.Impulses

open MeasureTheory Set Filter Function
open scoped Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Passage
open NewtonI Pair Transfer
noncomputable section
set_option maxHeartbeats 900000

namespace Side
variable {P : Arc} (J : Side P) {x d : ℝ}

lemma tail_moment (hd : 0 < d) (hl : d ≤ J.l) :
    (∫ x in d..J.l, P.moment (J.t x)) ≤ (120^3*P.m/P.Q^3)/d :=
  Integrate.inverse_two (J.c P.cmoment) hd hl
    (div_nonneg (mul_nonneg (by positivity) P.mm.le) (pow_pos P.QQ _).le)
    fun _ hx => J.linear_moment (Icc_subset_Icc_left hd.le hx) (hd.trans_le hx.1)

lemma moment_linear : (∫ x in (0:ℝ)..J.l, P.moment (J.t x)) ≤ 1728001*P.θ := by
  have hm := P.mm
  have hp := P.pp
  have hq := P.QQ
  have hh := P.h_pos
  have he := Integrate.const (J.c P.cmoment) J.nn hh.le
    (show 0 ≤ P.h*(P.m/P.p^3) by positivity) (show 0 ≤ (120^3*P.m/P.Q^3)/P.h by positivity)
    (fun _ hx hd => J.flat_moment hx hd) (J.tail_moment hh)
  rw [P.linear_moment_eq] at he
  apply he.trans_eq
  unfold Arc.h Arc.θ
  field_simp
  ring

lemma middle (h : 1 ≤ P.θ) (hc : P.peri ≤ J.l) :
    (∫ x in P.peri..J.l, P.moment (J.t x)) ≤ 4800*Real.log P.θ + 1728000 := by
  have hp := P.peri_pos
  have hd := P.cross_pos
  have hh := J.c P.cmoment
  apply Integrate.split hh hp.le hc (P.clocks h) (by norm_num)
  · intro b hb hbd
    apply (Integrate.log hh hp hb.2 hb.1 (C:=3200) fun _ hx =>
      J.parab_moment (Icc_subset_Icc hp.le hb.2 hx) (hp.trans_le hx.1)).trans
    have he := Real.log_le_log (div_pos (hp.trans_le hb.1) hp)
      (div_le_div_of_nonneg_right hbd hp.le)
    linarith [P.log_ratio]
  · intro h₁
    apply (J.tail_moment hd h₁).trans_eq
    rw [show 120^3*P.m/P.Q^3 = 1728000*P.cross by unfold Arc.cross; ring,
      mul_div_cancel_right₀ _ hd.ne']

lemma moment_log (h : 1 ≤ P.θ) :
    (∫ x in (0:ℝ)..J.l, P.moment (J.t x)) ≤ 1728001 + 4800*Real.log P.θ := by
  have hm := P.mm
  have hp := P.pp
  have hc := P.peri_pos
  have hl := Real.log_nonneg h
  have he := Integrate.const (J.c P.cmoment) J.nn hc.le
    (show 0 ≤ P.peri*(P.m/P.p^3) by positivity) (show 0 ≤ 4800*Real.log P.θ+1728000 by positivity)
    (fun _ hx hd => J.flat_moment hx hd) (J.middle h)
  rw [P.moment_eq] at he
  linarith

lemma moment_min :
    (∫ x in (0:ℝ)..J.l, P.moment (J.t x)) ≤
      1728001*min P.θ (1+max 0 (Real.log P.θ)) := by
  rw [mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 1728001)]
  refine le_min J.moment_linear ?_
  rcases le_total P.θ 1 with h|h
  · linarith [J.moment_linear,le_max_left (0:ℝ) (Real.log P.θ)]
  · linarith [J.moment_log h,le_max_right (0:ℝ) (Real.log P.θ),Real.log_nonneg h]

end Side

end
end NewtonI.Passage
