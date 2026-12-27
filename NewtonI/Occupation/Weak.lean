import NewtonI.Occupation.Cover
import NewtonI.Passage.Distribution

open MeasureTheory Set Filter Function
open scoped ENNReal Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Physical.Trial
noncomputable section
set_option maxHeartbeats 950000

open Pair Weights Particles Prefix CoulombR3.Section2 NewtonI.Occupation
open scoped Classical
set_option maxRecDepth 3500
variable {A : Cover.Family} (R : Trial A) {e : Edge A.n} {t u U : ℝ} {i j : Fin A.n}

variable {b : ℝ}

lemma small_scale (s : R.Stopped) (hi : ¬ R.G.isolated R.L e) (hu : 0 < U)
    (h : U ≤ R.Umin) : R.N*U^2*(R.G.path e).I ≤ 1 := by
  have hw := le_of_not_ge fun hw => hi ((R.proposition_local s).large e hw)
  have he : (R.G.path e).I ≤ R.N^(-(1/2:ℝ)+2*R.L.lam) := R.light_impulse s hw
  apply (mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu.le h 2) R.nn.le)
    he (R.G.path e).I_nn (mul_nonneg R.nn.le (sq_nonneg _))).trans
  change R.N * (R.N^(-(1:ℝ)/3) * R.N^(10*R.L.lam))^2 *
    R.N^(-(1/2:ℝ)+2*R.L.lam) ≤ 1
  rw [← Real.rpow_add R.nn,← Real.rpow_mul_natCast R.nn.le,
    mul_comm R.N,← Real.rpow_add_one R.nn.ne',← Real.rpow_add R.nn]
  apply Real.rpow_le_one_of_one_le_of_nonpos R.one
  have h₁ := R.L.hlam_lt
  norm_num at h₁
  push_cast
  linarith

lemma low_speed (ht : t ∈ R.P.J) (hq : U/2 < R.P.qAt e.l e.r t)
    (hr : R.P.r e.l e.r t ≤ U/6) (hv : ‖R.P.v e.l e.r t‖ ≤ U/6) (hu : 0 < U) :
    R.N*U^2*R.P.r e.l e.r t ≤ 36 := by
  have h : U/2 < R.P.r e.l e.r t + ‖R.P.v e.l e.r t‖ +
      Real.sqrt ((R.N*R.P.r e.l e.r t)⁻¹) :=
    (lt_min_iff.mp (show U/2 < min 1 _ from hq)).2
  have h₁ := pow_le_pow_left₀ (by positivity : 0 ≤ U/6)
    (show U/6 ≤ Real.sqrt ((R.N*R.P.r e.l e.r t)⁻¹) by linarith only [hr,hv,h]) 2
  have hp := mul_pos R.nn (R.P.rr e.ne ht)
  rw [Real.sq_sqrt (inv_pos.mpr hp).le,← one_div,le_div_iff₀ hp] at h₁
  linarith only [h₁]

lemma long_radius (e : Edge A.n) (j : ℕ) (hb : dyad j/6 ≤ b) :
    volume (((R.G.path e).J ∩ (R.G.path e).shell j) ∩ {v | (R.G.path e).r v ≤ b}) ≤
      ENNReal.ofReal (6*b/dyad j) := by
  apply (measure_mono (inter_subset_left.trans inter_subset_left)).trans
  rw [Weights.Pulse.J,Real.volume_Icc,sub_zero]
  apply ENNReal.ofReal_le_ofReal
  apply (R.P.duration.trans A.D.B.hT_le_one).trans
  rw [le_div_iff₀ (dyad_pos j)]
  linarith

lemma good_pull (s : R.Stopped) (l : R.light) (hi : ¬ R.G.isolated R.L e)
    {B : Set ℝ} (hs : B ⊆ R.P.J) (hu : R.Umin ≤ U) (hp : 0 < b) (hb : b ≤ U/6)
    (hr : ∀ t ∈ B, R.P.r e.l e.r t ≤ b) (hq : ∀ t ∈ B, U/2 < R.P.qAt e.l e.r t)
    (hf : 1 ≤ R.N*U^2*b) :
    volume B ≤ ENNReal.ofReal ((Curve.fastCost R.q.K+36)*b/U) := by
  let E := {t | U/6 ≤ ‖R.P.v e.l e.r t‖}
  let X := particle R s l e.l
  let Y := particle R s l e.r
  have hs' : B ∩ E ⊆ X.dom Y := by
    change B ∩ E ⊆ Icc 0 (min R.P.s R.P.s)
    rw [min_self]
    exact inter_subset_left.trans hs
  have h₁ := Curve.fast R.P.nn hu hp.le hs' (fun _ h => hr _ h.1)
    (fun _ h => h.2) hf
  have hU := R.U_pos.trans_le hu
  have hb' : Pair.scale A.n ≤ U := by
    apply le_trans _ hu
    exact le_mul_of_one_le_right (scale_pos R.P.size).le
      (Real.one_le_rpow R.one (by linarith [R.L.hlam_pos]))
  have h₂ := (R.G.path e).short_volume (B:=B \ E) (sdiff_subset.trans hs) hU hp.le
    (fun _ h => hr _ h.1) (fun _ h => R.low_speed (hs h.1)
      (hq _ h.1) ((hr _ h.1).trans hb) (le_of_not_ge h.2) hU) ((R.weak_I s hi).trans hb')
  rw [← inter_union_sdiff B E]
  apply (measure_union_le _ _).trans
  apply (add_le_add h₁ h₂).trans_eq
  have hc := Curve.fastCost_nn R.q.K
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring

end
end NewtonI.Physical.Trial
