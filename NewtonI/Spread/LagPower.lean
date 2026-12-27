import NewtonI.Spread.Growth

open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace NewtonI.Spread
open CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section3 SimpleGraph
open CoulombR3.Section2.Sync FirstEquality Specification
open CoulombR3.Section3.Spread
open VelocityTest hiding width trajectory gain gain_one gain_pos forward backward still start start' smooth atTime root_eq child
open CoulombR3.Section3.Lag (Circuit charge_pair box content box_mem box_m ball_eq box_eq sphere bounded_box slice_box update_mp patch Branches triangular)
open NewtonI.Lag
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 110000
set_option maxRecDepth 5000
set_option synthInstance.maxSize 8192
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] {G D : SimpleGraph V} {m k n : ℕ} {N M ζ x : ℝ} {w : Sym2 V → ℝ}
open CoulombR3.Section2.Particles CoulombR3.Section3.Coordinates PinMoment CoulombR3.Section3.Coordinates.Range Reduction.Blocks
open CoulombR3.Section3.Coordinates.Replay Repeat Reduction TreeVolume Restoration

open NewtonI.Physical NewtonI.Physical.Trial NewtonI.Timing
variable {A : Cover.Family} {P Q : Trial A} {H : Full A.n} {B : Coarse.Kit}
  {bg : Physical.Background} {err C₀ C a₀ d Z D₀ ε η θ : ℝ} {h₀ : 0 < err}
  {ch : FixedChoice bg err h₀} {Mp : ℕ} {K : ℝ≥0∞}
  {r : CoulombR3.Section3.Coordinates.Range}
  {q : Branch H} {J : H.coe.Subgraph} {a : Route r H} {p₁ : Seat a}
  {tree : G.IsTree} {o u v y : V} {ν : V → Measure RoughPin}
  {L : RoughSpatialField} {data : RoughFieldData B.Tbar B.T}
  {R M' W s t S : ℝ} {z z' : PhasePoint}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine CoulombR3.Section3.Coordinates.Range.g
variable {u₀ v₀ : a.J.verts} {t₀ : Pins.Times A.n} {z₂ : Phases (Ed a.q) × PhasePoint}
  {time₀ : TreeVolume.Times a.q} {Y : Full A.n} {G₀ : ℝ}
variable {pair : a.J.verts × a.J.verts}


variable {b u₁ u₂ v₁ v₂ : ℝ} {i j l p : ℕ} {u' v' : ℝ≥0∞}

structure LagFixed (B : Coarse.Kit) (L : RoughSpatialField) (k : ℕ) (b : ℝ) : Prop where
  scale : 32 ≤ b
  size : (k:ℝ)+1 ≤ b
  speed : Bound b (NewtonI.Lag.gain B L) 1
  step : ∀ i ≤ k, Bound b (NewtonI.Lag.stretch B L i) 1
  duration : Bound b (B.T - -B.Tbar) 1
  ball : Bound b unitBallVolumeR3 1

lemma lag_fixed (B : Coarse.Kit) (L : RoughSpatialField) (k : ℕ) :
    ∀ᶠ b : ℝ in atTop, LagFixed B L k b := by
  have a : ∀ᶠ b : ℝ in atTop, ∀ i ≤ k, |NewtonI.Lag.stretch B L i| ≤ b :=
    (Set.finite_Iic k).eventually_all.mpr (fun i _ => eventually_ge_atTop _)
  filter_upwards [a,eventually_ge_atTop (32:ℝ),eventually_ge_atTop ((k:ℝ)+1),
    eventually_ge_atTop |NewtonI.Lag.gain B L|,eventually_ge_atTop |B.T - -B.Tbar|,
    eventually_ge_atTop |unitBallVolumeR3|] with b u s i j l h
  have p : 2 ≤ b := by linarith only [s]
  exact ⟨s,i,.fixed p j,fun i d => .fixed p (u i d),.fixed p l,.fixed p h⟩

lemma lag_bound (g : LagFixed B L k b) (c : Bound b C 16) (r : Bound b R 8) (hi : i ≤ k) :
    Bound b (NewtonI.Lag.constant B L C R i) (300*(k+1)) := by
  have h := c.large
  have two : Bound b 2 1 := .small h (by norm_num)
  have a : Bound b 27 1 := .fixed h (by rw [abs_of_pos (by norm_num)];linarith only [g.scale])
  have d : Bound b ((i:ℝ)+1) 1 := .fixed h (by
    rw [abs_of_nonneg (by positivity)]
    exact le_trans (by gcongr) g.size)
  have u := g.ball.pow 2
  have x := (a.mul (c.pow 6)).mul u
  have y := two.mul (g.speed.mul (c.mul c))
  have st := (two.mul c).maximum ((g.step i hi).mul (two.mul y))
  have tr : Bound b (NewtonI.Lag.trailConst B L C i) 158 := ((c.pow 3).mul (st.pow 3)).mul u
  have cross := (x.mul (tr.pow (i-2))).mul (((r.pow 3).mul (r.pow 3)).mul u)
  have g₀ := (cross.mul ((c.pow 2).pow (i-3))).mul (d.pow 3)
  exact ((g₀.mul ((two.mul c).pow (i-2))).mul g.duration).weak (by omega)

lemma allowance_bound (g : LagFixed B L k b) (c : Bound b C 16) (r : Bound b R 8) :
    Charge b (Loop.allowance B L C R k) (500*(k+1)) := by
  have z : ((Finset.range (k+1)).card:ℝ) ≤ b := by simpa using g.size
  have p : Charge b (volume B.interval) 1 := by rw [Coarse.Kit.interval,Real.volume_Icc];exact g.duration.pay
  have q : Charge b (leaf C) 130 := ((c.pow 8).mul (g.ball.pow 2)).pay
  have a (i) (m : i ∈ Finset.range (k+1)) (j) (s : j ∈ Finset.range (k+1)) :
      Charge b (ENNReal.ofReal (NewtonI.Lag.constant B L C R i) * volume B.interval ^ j *
        leaf C ^ j) (450*(k+1)) := by
    have im := Finset.mem_range.mp m
    have js := Finset.mem_range.mp s
    exact (((lag_bound g c r (by omega : i ≤ k)).pay.mul (p.pow j)).mul (q.pow j)).weak (by omega)
  have e := Charge.sum (s:=Finset.range (k+1)) c.large z (fun i hi => Charge.sum c.large z (a i hi))
  exact e.weak (by omega)


end
end NewtonI.Spread

