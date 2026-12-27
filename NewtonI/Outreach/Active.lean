import NewtonI.Outreach.Boost

open MeasureTheory Set Filter Function
open scoped ENNReal Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Physical.Trial
noncomputable section
set_option maxHeartbeats 950000

open Pair Weights Particles Prefix Passage CoulombR3.Section2
open scoped Classical
set_option maxRecDepth 3500
variable {A : Cover.Family} (R : Trial A) {e f : Edge A.n} {t u : ℝ} {i j : Fin A.n}

open Local

lemma nonbinary_slow (h : 1 < (R.G.extra e).Λ) :
    ¬ R.P.tiny e ∧ R.G.Q e < R.N^(-R.q.c) ∧ R.N^(0.06:ℝ) < R.G.w e := by
  obtain ⟨⟨hs,ht⟩,hw⟩ := (R.G.path e).mult_active (b:=A.b) (c:=R.q.c) (D:=R.q.D) h
  refine ⟨?_,ht,hw.trans_le (((R.G.path e).raw.pos_le
    (R.G.path e).origin (R.G.path e).dd).trans (R.G.extra e).mass_bounds.1)⟩
  intro hb
  have he := R.binary_Q hb
  rw [Cover.Family.S,A.scale] at he
  exact hs.not_ge he

lemma active (s : R.Stopped) (h : 1 < (R.G.extra e).Λ) : R.passing e := by
  obtain ⟨hb,_,hw⟩ := R.nonbinary_slow h
  have h₁ := R.L.hlam_lt
  norm_num at h₁
  exact ⟨(R.proposition_local s).large e
    ((Real.rpow_le_rpow_of_exponent_le R.one (by linarith : 2*R.L.lam ≤ 0.06)).trans hw.le),hb⟩

lemma tidal_b (a : R.traceSize) : tidal A ≤ A.b := by
  apply le_trans _ (R.vel_b a)
  rw [← R.vel_cost]
  unfold core
  linarith [A.mass,A.D.B.hEmax,Nat.cast_nonneg (α:=ℝ) R.q.K]

lemma pass_relative (s : R.Stopped) (a : R.traceSize) (h : R.passing e) (ht : t ∈ R.P.J) :
    ‖R.P.v e.l e.r t‖ ≤ A.b^2*R.G.Q e := by
  have he := (R.arc s h).velocity ht
  rw [R.arc_Q] at he
  have hh := (R.max_fall s h ht).trans
    (mul_le_mul_of_nonneg_right (R.depth_b s h) (R.G.QQ e).le)
  rw [← R.P.ug]
  apply he.trans
  change tidal A*R.G.Q e + 2*(R.arc s h).fall t ≤ _
  have hp : tidal A + 2*A.b ≤ A.b^2 := by nlinarith [R.tidal_b a,R.vel_b a,R.big_vel]
  linarith only [hh,mul_le_mul_of_nonneg_right hp (R.G.QQ e).le]

theorem active_velocity (s : R.Stopped) (a : R.traceSize) (h : 1 < (R.G.extra e).Λ)
    (ht : t ≤ R.P.s) : ‖R.P.v e.l e.r (max t 0)‖ ≤ R.N^(-R.q.c/2) := by
  apply (R.pass_relative s a (R.active s h) ⟨le_max_right ..,max_le ht R.P.origin⟩).trans
  apply (mul_le_mul_of_nonneg_left (R.nonbinary_slow h).2.1.le (sq_nonneg A.b)).trans
  rw [R.scale]
  change (R.N^R.q.κ)^2 * _ ≤ _
  rw [← Real.rpow_mul_natCast R.nn.le,← Real.rpow_add R.nn]
  apply Real.rpow_le_rpow_of_exponent_le R.one
  push_cast
  linarith [R.q.hc]

lemma focus_inverse (hq : R.N^(-R.q.c) ≤ R.G.Q e) (hh : 1 ≤ R.G.θ e) :
    R.N^(1-2*R.q.c) ≤ R.invR e (R.G.τ e) := by
  have he : R.N^(1-2*R.q.c) ≤ R.N*R.G.Q e^2 := by
    apply le_trans _ (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Real.rpow_nonneg R.nn.le _) hq 2) R.nn.le)
    rw [← Real.rpow_mul_natCast R.nn.le,mul_comm R.N,← Real.rpow_add_one R.nn.ne']
    exact le_of_eq (by congr 1; push_cast; ring)
  apply he.trans
  have hn := R.nn
  have hp := R.G.pp e
  have hd := R.G.QQ e
  rw [Edges.θ,← one_div,le_div_iff₀ (by positivity)] at hh
  change _ ≤ (R.G.p e)⁻¹
  rw [← one_div,le_div_iff₀ hp]
  linarith only [hh]

lemma high_passage (s : R.Stopped) (a : R.traceSize) (hc : R.q.c ≤ 1/10)
    (hq : R.N^(-R.q.c) ≤ R.G.Q e) (hh : 1 ≤ R.G.θ e) : R.deep e := by
  have h₁ := R.L.hlam_lt
  norm_num at h₁
  refine ⟨⟨?_,?_⟩,hh⟩
  · by_contra hn
    have he := (R.focus_inverse hq hh).trans (R.weak_inverse s a hn (R.G.nearest e))
    exact (Real.rpow_lt_rpow_of_exponent_lt R.G.N_one
      (by linarith : 1/2+3*R.L.lam < 1-2*R.q.c)).not_ge he
  · intro hb
    have he := hq.trans (show R.G.Q e ≤ R.N^(-(1/3:ℝ)+R.L.nu) from R.binary_fuse hb)
    exact (Real.rpow_lt_rpow_of_exponent_lt R.G.N_one
      (by linarith [R.L.hnu_lt] : -(1/3:ℝ)+R.L.nu < -R.q.c)).not_ge he

theorem fast_mass (s : R.Stopped) (a : R.traceSize) (hc : R.q.c ≤ 1/10)
    (hq : R.N^(-R.q.c) ≤ R.G.Q e) (hh : 1 ≤ R.G.θ e) :
    R.N^(1-2*R.q.c) ≤ boostC A * Real.log R.N * R.G.w e := by
  have hl : R.Z ≤ Real.log R.N :=
    mul_le_of_le_one_left (log_pos_of_three_le R.P.sample).le R.P.a.one
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hl (boost_pos A).le) (R.G.ww e).le)
  apply le_trans _ (R.boosted_mass s (R.high_passage s a hc hq hh))
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (Real.rpow_nonneg R.nn.le _) hq 2) R.nn.le)
  rw [← Real.rpow_mul_natCast R.nn.le,mul_comm R.N,← Real.rpow_add_one R.nn.ne']
  exact le_of_eq (by congr 1; push_cast; ring)

end
end NewtonI.Physical.Trial
