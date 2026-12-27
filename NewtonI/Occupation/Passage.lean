import NewtonI.Occupation.Distribution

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

open Passage

abbrev arc (s : R.Stopped) (h : R.passing e) := R.P.passage (R.incident s h.1 h.2)
lemma signal (s : R.Stopped) (h : R.passing e) :
    (R.arc s h).pulse R.P.a = R.G.path e := R.P.pulse_eq _

lemma arc_Q (s : R.Stopped) (h : R.passing e) : (R.arc s h).Q = R.G.Q e :=
  (R.P.q0 e.l e.r).trans (R.P.pulseQ e.ne).symm

lemma arc_theta (s : R.Stopped) (h : R.passing e) : (R.arc s h).θ = R.G.θ e := by
  refine Eq.trans ?_ (R.G.θ_eq e).symm
  change (A.n:ℝ)⁻¹ * (R.G.p e)⁻¹ / (R.arc s h).Q^2 =
    (A.n:ℝ)⁻¹ * (R.G.p e)⁻¹ / (R.G.Q e)^2
  rw [R.arc_Q]

lemma transfer_bounds {Y : Pulse} (X : Arc) (a : Arc.Parameters) (hy : X.pulse a = Y)
    (E : Extra Y) {κ df : ℝ}
    (hb : X.b = (X.n:ℝ)^κ) (hp : 0 ≤ df) (hl : df ≤ κ)
    (hi : X.I ≤ X.b^100*Real.sqrt (Y.Z*E.w/X.n))
    (hd : Y.φ E.w * Y.depth X.τ ≤ (X.n:ℝ)^df)
    (hf : depthFraction κ X.n ≤ 1) (hs : shallow κ X.K X.n ≤ 1) :
    ∃ E' : Extra (X.pulse a), E'.w = E.w ∧ X.PulseBounds E' κ df := by
  subst Y
  rw [Pulse.depth,X.pulse_Q] at hd
  exact ⟨E,rfl,X.lemma_pulse E hb hp hl hi hd hf hs⟩

theorem pulse (s : R.Stopped) (h : R.passing e) :
    ∃ E' : Extra ((R.arc s h).pulse R.P.a), E'.w = R.G.w e ∧
      (R.arc s h).PulseBounds E' R.q.κ R.q.df := by
  have hd := s.depth e h.2
  rw [R.G.θ_eq] at hd
  exact transfer_bounds (R.arc s h) R.P.a (R.signal s h) (R.G.extra e)
    (κ:=R.q.κ) (df:=R.q.df) R.scale R.q.hf.le R.q.shallow
    (s.impulse e) hd R.ready.arc.2.2.1 R.ready.arc.2.2.2

lemma penetration (s : R.Stopped) (h : R.passing e) : R.G.θ e ≤ R.N^R.q.df := by
  obtain ⟨_,_,hb⟩ := R.pulse s h
  exact (R.arc_theta s h).ge.trans hb.penetration

lemma incident_I (s : R.Stopped) (h : R.passing e) :
    R.P.I e.l e.r ≤ 28802*R.G.Q e*min (R.G.θ e) (Real.sqrt (R.G.θ e)) := by
  have he := (R.arc s h).impulse_upper
  rw [R.arc_Q,R.arc_theta] at he
  exact he

theorem incident_strict (s : R.Stopped) (h : ¬ R.P.tiny e) :
    R.P.I e.l e.r < A.b^100*R.G.Q e := by
  have hq := R.G.QQ e
  by_cases hi : R.G.isolated R.L e
  · have hp : R.passing e := ⟨hi,h⟩
    have ht : R.G.θ e ≤ A.b := (R.penetration s hp).trans
      ((Real.rpow_le_rpow_of_exponent_le R.one R.q.shallow).trans R.scale.ge)
    have hc : 28802 < A.b^99 := (show (28802:ℝ) < 2^99 by norm_num).trans_le
      (pow_le_pow_left₀ (by norm_num) A.large _)
    refine lt_of_le_of_lt (R.incident_I s hp) ?_
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left ((min_le_left _ _).trans ht) (by positivity)) ?_
    linarith only [mul_lt_mul_of_pos_right hc (mul_pos hq A.bp)]
  · have hh : A.S*A.b < R.G.Q e :=
      lt_of_not_ge fun he => h ((R.P.small e.ne).mpr he)
    exact (R.weak_I s hi).trans_lt ((A.scale.ge.trans
      (le_mul_of_one_le_right A.D.hs.le A.b1)).trans_lt (hh.trans_le
        (le_mul_of_one_le_left hq.le (one_le_pow₀ A.b1))))

end
end NewtonI.Physical.Trial
