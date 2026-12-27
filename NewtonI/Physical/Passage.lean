import NewtonI.Physical.Mass

open MeasureTheory Set Filter Function
open scoped ENNReal Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Physical
noncomputable section
set_option maxHeartbeats 950000

open Pair Weights Particles
open scoped Classical
set_option maxRecDepth 3200

namespace Prefix
variable {A : Cover.Family} (P : Prefix A) {t : ℝ} {i j k : Fin A.n}

open Passage

lemma Q_lower_r (h : i ≠ j) (hq : (P.pulse h).Q < 1) :
    (P.pulse h).r 0 ≤ (P.pulse h).Q := by
  change P.r i j 0 ≤ q A.n (P.y i j 0) (P.v i j 0)
  rw [q_eq hq (le_refl (P.pulse h).Q)]
  exact (le_add_of_nonneg_right (norm_nonneg _)).trans (le_add_of_nonneg_right (Real.sqrt_nonneg _))

/-- Hypotheses used only on isolated edges which are not binaries. -/
structure Incident (h : i ≠ j) (δ : ℝ) : Prop where
  init : P.Initial
  large : 10^8 ≤ A.T*A.b
  notBinary : ¬ binary A.b P.x i j
  impulse : P.I i j ≤ A.b^100*(P.pulse h).Q
  fraction : 0 ≤ δ
  small : δ*budget A.H (2*A.M) A.b^2 ≤ A.T/10^6
  shell : ∃ t ∈ P.J, ∀ u ∈ P.J, ‖P.g i j u‖ ≤ δ*P.qAt i j t

variable {δ : ℝ} {h : i ≠ j}

lemma q0 (i j : Fin A.n) : q A.n (P.y i j 0) (P.u i j 0) = speedScale P.x i j := by
  rw [P.y_zero,P.u_zero]; rfl

def passage (a : P.Incident h δ) : Arc where
  n := A.n
  s := P.s
  T := A.T
  H := A.H
  M := 2*A.M
  b := A.b
  δ := δ
  G := δ*P.qAt i j a.shell.choose
  τ := P.τ i j
  y := P.y i j
  u := P.u i j
  g := P.g i j
  F := P.F i j
  sample := P.size
  orbit := P.orbit h
  time := A.D.B.hT
  duration := P.duration
  short := by have ht : A.T < 0.089 := A.short; linarith
  window := A.quadratic
  base := P.g_zero i j
  support := by linarith [A.mass]
  position := (P.bounds a.init i j).1
  speed := (P.bounds a.init i j).2
  nearest := P.nearest i j
  minimal := P.minimal i j
  large := a.large
  outside := by rw [P.q0]; exact lt_of_not_ge a.notBinary
  start := by
    rw [P.q0,P.y_zero]
    exact (((start_iff P.x A.b).mp a.init.start) i j h).2 a.notBinary
  primitive := a.shell.choose_spec.2
  fraction := a.fraction
  isolated := ⟨_,a.shell.choose_spec.1,by rw [P.ug]; exact le_rfl⟩
  impulse := by rw [P.q0,← P.pulseQ h]; exact a.impulse
  small := a.small

theorem pulse_eq (a : P.Incident h δ) : (P.passage a).pulse P.a = P.pulse h := by
  have he : (P.passage a).qAt = P.qAt i j := by
    funext t
    change q A.n (P.y i j t) (P.u i j t+P.g i j t) = _
    rw [P.ug]; rfl
  unfold Arc.pulse pulse
  congr 1

lemma transfer_geometry {Y : Pulse} {a : Arc.Parameters} {κ df C : ℝ} (X : Arc)
    (hy : X.pulse a = Y) (E : Extra Y)
    (hb : X.b = (X.n:ℝ)^κ) (hp : 0 ≤ df) (hl : df ≤ κ)
    (hi : X.I ≤ X.b^100*Real.sqrt (Y.Z*E.w/X.n))
    (hd : Y.φ E.w * Y.depth X.τ ≤ (X.n:ℝ)^df)
    (hf : depthFraction κ X.n ≤ 1) (hs : shallow κ X.K X.n ≤ 1)
    (hc : 120 ≤ C) (ht : 2 ≤ C*X.T) (hu : 2*X.C*X.b ≤ C) :
    Geometry Y X.τ C := by
  subst Y
  rw [Pulse.depth,X.pulse_Q] at hd
  exact X.geometry_of_stops E hb hp hl hi hd hf hs hc ht hu

end Prefix

end
end NewtonI.Physical
