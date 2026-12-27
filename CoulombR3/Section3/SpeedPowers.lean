import CoulombR3.Section3.SpeedPair
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace CoulombR3.Section3.VelocityTest
open Section1 Section2 SimpleGraph Section2.Sync FirstEquality Specification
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
  {R M' W s t S : ℝ}  {z z' : PhasePoint}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine Coordinates.Range.g

open PrefixMass
variable {e f : LocalEdge P} {p : LocalTestParams} {Q h ρ : ℝ}
    (tr : Stop.Track B A P)

variable {D I₀ : Full n}
    (run : Equipped r B U bM ε d Z D₀ A b₀ η θ C k b n K data)
    (pr : Prepared r B A D₀ Z M₀ hn hc)

structure LocalNumbers (r : Coordinates.Range) (θ η : ℝ) : Prop where
  tiny : 10^8*((r.g:ℝ)+1)^4*r.α < r.p.a
  small : θ ≤ r.p.nu
  step : η < 1/100
  slow : r.γ ≤ r.p.nu
  pos : 0 < θ

structure Row (p : LocalTestParams) (ρ h : ℝ) : Prop where
  floor : p.a ≤ ρ
  low : 2*ρ ≤ h
  high : ρ ≤ 1/100
  cap : h ≤ 1/10

lemma dyadic (p : LocalTestParams) : Row p p.rho (p.sigma/2) := by
  have l := p.hlam_lt
  norm_num at l
  constructor <;> simp only [LocalTestParams.a,LocalTestParams.rho,LocalTestParams.sigma] <;>
    linarith [p.hlam_pos]

lemma star (p : LocalTestParams) : Row p p.rhoStar p.lamStar := by
  have l := p.hlamStar_lt
  norm_num at l
  constructor <;> (try simp only [LocalTestParams.a_eq,LocalTestParams.rhoStar]) <;>
    linarith [p.hlam_pos,p.hlamStar_lo]

lemma Row.pos (u : Row p ρ h) : 0 < ρ := p.a_pos.trans_le u.floor
lemma Row.hp (u : Row p ρ h) : 0 < h := by linarith [u.pos,u.low]
lemma LocalNumbers.scale (u : LocalNumbers r θ η) : 10^5*((r.g:ℝ)+1)*r.α < r.p.a := by
  have b : (r.g:ℝ)+1 ≤ ((r.g:ℝ)+1)^4 := le_self_pow₀ (by simp) (by decide)
  have v := mul_le_mul_of_nonneg_right b r.ha.le
  linarith [u.tiny,show 0 ≤ ((r.g:ℝ)+1)^4*r.α by have := r.ha;positivity]

def expense (r : Coordinates.Range) := 24*Restoration.top r*r.g
lemma LocalNumbers.financial (u : LocalNumbers r θ η) :
    debt r + 15*r.p.nu + 11*θ + expense r < r.p.a/2 := by
  have y := mul_le_mul_of_nonneg_left r.hα.le (Nat.cast_nonneg (α:=ℝ) r.g)
  have d := debt_le u.tiny
  unfold expense Restoration.top
  linarith [u.scale,u.small,r.p.hnu_pos,r.hα,r.ha,r.p.a_pos,
    mul_nonneg (Nat.cast_nonneg (α:=ℝ) r.g) r.p.hnu_pos.le]

end
end CoulombR3.Section3.VelocityTest
