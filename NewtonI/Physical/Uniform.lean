import NewtonI.Physical.Primitive

open MeasureTheory Set Filter Function
open scoped ENNReal Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Physical
noncomputable section
set_option maxHeartbeats 950000

open Pair Weights Particles
open scoped Classical
set_option maxRecDepth 3200

open CoulombR3.Section2 Prefix Passage Local
namespace Trial
variable {A : Cover.Family} (R : Trial A) {e f : Edge A.n} {t : ℝ}

lemma enhance (e : Edge A.n) : (R.G.extra e).R ≤ R.C := by
  have hd : (A.n:ℝ)^R.q.D ≤ A.b :=
    (Real.rpow_le_rpow_of_exponent_le R.one R.q.deep).trans R.scale.ge
  apply (R.P.extra_bound (c:=R.q.c) R.init hd e).trans
  rw [R.scale]
  exact pow_le_pow_right₀ (R.scale ▸ A.b1)
    (show 2*profilePower A+3 ≤ Settings.power (profilePower A) by unfold Settings.power; omega)

lemma binary_track (s : R.Stopped) (hb : R.P.tiny e) :
    Tracked (R.G.path e) A.b (Prefix.B A) :=
  R.P.track e.ne (R.P.valid R.init hb) (R.binary_errors s hb) R.small

lemma binary_geometry (s : R.Stopped) (hb : R.P.tiny e) :
    Geometry (R.G.path e) (R.G.τ e) R.C := by
  apply (R.binary_track s hb).geometry (R.G.nearest e) (R.G.minimal e) _ R.large
  rw [Prefix.B,R.scale]
  exact R.ready.binary

lemma passage_geometry (s : R.Stopped) (hi : R.G.isolated R.L e) (hb : ¬ R.P.tiny e) :
    Geometry (R.G.path e) (R.G.τ e) R.C := by
  let a := R.incident s hi hb
  have hd := s.depth e hb
  rw [R.G.θ_eq] at hd
  have hu : 2*((6+2*A.H)*(2*A.M))*A.b ≤ R.C := by rw [R.scale]; exact R.ready.passage
  exact transfer_geometry (R.P.passage a) (R.P.pulse_eq a) (R.G.extra e)
    (κ:=R.q.κ) (df:=R.q.df) R.scale R.q.hf.le R.q.shallow
    (s.impulse e) hd R.ready.arc.2.2.1 R.ready.arc.2.2.2 R.high R.ready.time hu

theorem uniform (s : R.Stopped) (hi : R.G.isolated R.L e) :
    Weights.Uniform (R.G.extra e) (R.G.τ e) R.C := by
  refine ⟨?_,R.ready.block,R.ready.log,R.ready.cost,R.ready.back,R.enhance e⟩
  by_cases hb : R.P.tiny e
  · exact R.binary_geometry s hb
  · exact R.passage_geometry s hi hb

theorem sizes (s : R.Stopped) : R.G.Sizes R.L R.K :=
  R.G.sizes_of_uniform R.L R.large R.ready.common R.ready.sizes R.slow_q
    (fun _ hi => R.uniform s hi)

theorem tracked (s : R.Stopped) (hb : R.P.tiny e) :
    (∀ t ∈ R.P.J, (3/2:ℝ)*A.S < R.P.r e.l e.r t*A.b^20 ∧
      R.P.r e.l e.r t + ‖R.P.v e.l e.r t‖ ≤ (binaryC A.D.B.L0-1)*A.b^10*A.S ∧
      ∀ l : Fin 2, ‖R.P.two e.l e.r t l - A.D.trace (Binary.select e.l e.r R.P.x) t l‖ ≤
        (3+A.H)*A.b^A.p*R.ε) ∧
    R.P.I e.l e.r ≤ A.S*A.b^40 ∧ R.G.star e ≤ 2*A.b^60 ∧
    R.G.w e ≤ 41*R.C^6*(A.b^40*A.S⁻¹) := by
  have hv := R.P.valid R.init hb
  have hc := R.binary_errors s hb
  have hm := R.P.binary_mass e.ne hv hc R.small
  refine ⟨fun _ ht => ⟨R.P.separation hv hc R.small ht,R.P.outer hv hc R.small ht,
    R.P.tracked_members hv hc R.small ht⟩,hm.1,hm.2,?_⟩
  have hu := R.uniform s (R.binary_isolated s hb)
  apply hu.weight_cap.trans
  have he : (R.G.path e).S = A.S := A.scale.symm
  rw [← he]
  exact mul_le_mul_of_nonneg_left (amp_binary (R.binary_track s hb) (R.G.nearest e))
    (by positivity)

end Trial

end
end NewtonI.Physical
