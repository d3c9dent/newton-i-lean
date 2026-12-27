import CoulombR3.Section3.SpreadLevels
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace CoulombR3.Section3.Spread
open Section1 Section2 SimpleGraph Section2.Sync FirstEquality Specification VelocityTest
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] {G D : SimpleGraph V} {m k n : ℕ} {N M ζ x : ℝ} {w : Sym2 V → ℝ}

open Section2.Particles Diagonal Orbit Coordinates PinMoment Coordinates.Range Reduction.Blocks
open Coordinates.Replay Repeat Reduction TreeVolume Restoration TreeVolume.Kick
variable {P : GroupSystem n} {H : Full n} {B : ExtendedBackground}
  {A b₀ bM d Z D₀ ε η θ C : ℝ} {r : Coordinates.Range} {U : Pins.Calibration}
  {i j b l M₀ : ℕ} {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {K : ℝ≥0∞}
  {q : Branch H} {J : H.coe.Subgraph} {a : Route r H} {p₁ : Seat a}
  {tree : G.IsTree} {o u v y : V} {ν : V → Measure RoughPin}
  {L : RoughSpatialField} {data : RoughFieldData B.Tbar B.T}
  {R M' W s t S : ℝ} {z z' : PhasePoint}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine Coordinates.Range.g

variable {u₀ v₀ : a.J.verts} {t₀ : Pins.Times n} {z₂ : Phases (Ed a.q) × PhasePoint}
  {time₀ : TreeVolume.Times a.q} {Y : Full n} {G₀ : ℝ}

variable {a₁ b₁ x₁ F : ℝ}

structure Numbers (r : Coordinates.Range) (θ η : ℝ) : Prop extends LocalNumbers r θ η where
  narrow : 10^6*((r.g:ℝ)+1)^2*r.ζ < mu₁
  gam : 2*r.γ ≤ θ
  grow : η ≤ θ

namespace Numbers
variable (p : Numbers r θ η)
include p
lemma base : r.ζ < mu₁/10^6 ∧ (r.g:ℝ)*r.ζ < mu₁/10^6 := by
  have := mul_le_mul_of_nonneg_right (show (r.g:ℝ)+1 ≤ ((r.g:ℝ)+1)^2 from
    le_self_pow₀ (by simp) (by decide)) (by linarith [r.p.hlam_pos,r.hz] : 0 ≤ r.ζ)
  constructor <;> linarith [p.narrow,r.p.hlam_pos,r.hz,mul_nonneg
    (Nat.cast_nonneg (α:=ℝ) r.g) (by linarith [r.p.hlam_pos,r.hz] : 0 ≤ r.ζ)]
lemma funds : r.α < mu₁/10^6 ∧ debt r < mu₁/10^6 ∧ θ < mu₁/10^6 := by
  have t := p.toLocalNumbers.scale
  have d := debt_le p.tiny
  have m := mul_nonneg (Nat.cast_nonneg (α:=ℝ) r.g) r.ha.le
  have e := p.base.1
  rw [r.p.a_eq] at t d
  exact ⟨by linarith [r.ha,r.hz],by linarith [r.hz,r.p.hlam_pos],
    by linarith [p.small,r.hα,r.hz,r.ha]⟩

lemma room (a : Route r H) (l : a₁ ≤ r.α) : 4*coarse r H a.mode+2*a₁+θ ≤ mu₁/2 := by
  linarith [p.funds.1,p.funds.2.2,p.base.1,(coarse_bounds r H a.mode).2,r.hz,mu₁_pos]
lemma paid (a : Route r H) (l : a₁ ≤ r.α) :
    debt r + 2*a₁+13*θ+12*coarse r H a.mode * insideCost a.q a.J < mu₁ := by
  have h : (insideCost a.q a.J:ℝ) ≤ 2*r.g := by exact_mod_cast inside_le a
  have t := mul_le_mul_of_nonneg_left h (show 0 ≤ coarse r H a.mode from
    (FirstEquality.top_pos r).le.trans (coarse_bounds ..).1)
  have b := mul_le_mul_of_nonneg_right (show coarse r H a.mode ≤ r.ζ from
    by linarith [(coarse_bounds r H a.mode).2,r.hz,r.p.hlam_pos])
    (Nat.cast_nonneg (α:=ℝ) r.g)
  linarith [p.funds.1,p.funds.2.1,p.funds.2.2,p.base.2,mu₁_pos]
lemma high (a : Route r H) : coarse r H a.mode < mu₁ - θ := by
  linarith [(coarse_bounds r H a.mode).2,r.hz,p.funds.2.2,p.base.1,mu₁_pos]
end Numbers

end
end CoulombR3.Section3.Spread
