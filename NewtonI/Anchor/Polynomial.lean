import NewtonI.Anchor.Fixed

open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace NewtonI.Anchor
open CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section3 SimpleGraph
open CoulombR3.Section2.Sync FirstEquality Specification
open CoulombR3.Section3.Spread (cycle_rank rank_formula rank_map rising only_grow)
open VelocityTest hiding width trajectory gain gain_one gain_pos forward backward still start start' smooth atTime root_eq child
open CoulombR3.Section3.Lag (Circuit charge_pair box content box_mem box_m ball_eq box_eq sphere bounded_box slice_box update_mp patch Branches triangular)
open NewtonI.Lag NewtonI.Spread
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 110000
set_option maxRecDepth 5000
set_option synthInstance.maxSize 8192
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] {G D : SimpleGraph V} {m k n : ℕ} {N M ζ : ℝ} {w : Sym2 V → ℝ}
open CoulombR3.Section2.Particles CoulombR3.Section3.Coordinates PinMoment CoulombR3.Section3.Coordinates.Range Reduction.Blocks
open CoulombR3.Section3.Coordinates.Replay Repeat Reduction TreeVolume Restoration

open NewtonI.Physical NewtonI.Physical.Trial NewtonI.Timing
variable {A : Cover.Family} {P Q : Trial A} {H : Full A.n} {B : Coarse.Kit}
  {bg : Physical.Background} {err C₀ C a₀ d Z D₀ ε η θ : ℝ} {h₀ : 0 < err}
  {ch : FixedChoice bg err h₀} {Mp : ℕ} {K : ℝ≥0∞}
  {r : CoulombR3.Section3.Coordinates.Range}
  {q : Branch H} {J : H.coe.Subgraph} {a : Route r H} {p₁ : Seat a}
  {tree : G.IsTree} {u v y : V} {ν : V → Measure RoughPin}
  {L : RoughSpatialField} {data : RoughFieldData B.Tbar B.T}
  {R M' W s t S : ℝ} {z z' : PhasePoint}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine
variable {u₀ v₀ : a.J.verts} {t₀ : Pins.Times A.n} {z₂ : Phases (Ed a.q) × PhasePoint}
  {time₀ : TreeVolume.Times a.q} {Y : Full A.n} {G₀ : ℝ}
variable {pair : a.J.verts × a.J.verts}

attribute [local instance high] smulPair smulPhase
variable {y₁ y₂ v₁ v₂ : V} {j₁ j₂ : I} {p : I → RoughPin} {Z₃ : V → PhasePoint}
  {ρ ρ₀ bM H₁ D₁ δ₁ τ Δ O : ℝ} {x : Pair} {fixed mode : Bool}

open NewtonI.Seed
open FirstEquality (power)
open NewtonI.Speed (Maximal)
variable {X : Tree.Sample A.n → Trial A} {σ : Passage.Arc.Parameters} {a₁ b₁ M₁ : ℝ}
  {t₁ : Pass bg h₀ H} {tm : Timer t₁} {z₀ : TreeVolume.Config (Ed t₁.q)}
  {m₀ : Badge A t₁} {r₁ : Bid A t₁.q} {y₀ : Tree.Sample A.n}
  {b₀ : Stop.Known X (qChoice bg err h₀) σ}

open NewtonI.Coordinates
variable {I₀ J₀ : Full A.n} {S₀ : Finset (PairId A.n)} {e₀ f₀ : PairId A.n}

variable {e f : Physical.Edge A.n}
open scoped Sym2

open NewtonI.Coarse (phaseAt)
open CoulombR3.Section3.Anchor (Input PinsLeft Others rest merge merge_same merge_other merge_m
  area_pos area_scale rangeBox)
open NewtonI.Predict (depth)

open NewtonI.Tree (priceData PriceData ceilingR roughCost capD roughLimit massLimit LawBounds)
open TreeVolume.Kick
namespace Mount

open NewtonI.Speed (law Sheet)
open CoulombR3.Section3.Anchor.Model
variable {h : Mount t₁} {test : Input h.slot → ℝ≥0∞} {j : Core t₁.q t₁.J}
  (sheet : Sheet Q ch Mp C₀ a₀ t₁)

open NewtonI.Coarse (LocalFee radius₀ tariff_bound)
open NewtonI.Tree.PriceData
open NewtonI.Rough (Large Cost)
variable {b : ℝ}

lemma plus_charge {U V : ℝ≥0∞} (a : Charge b U n) (z : Charge b V n) :
    Charge b (U+V) (n+1) := by
  refine ⟨a.large,(add_le_add a.le z.le).trans ?_⟩
  rw [pow_succ,←mul_two]
  exact mul_le_mul_right (show (2:ℝ≥0∞) ≤ ENNReal.ofReal b by
    simpa using ENNReal.ofReal_le_ofReal a.large) _

variable (gp : Pool ch a₀ A.n A.b)
include gp
lemma area_bound {i : ℕ} (p : 0 ≤ W) (z : Bound (wallet bg A.b) W i) :
    Charge (wallet bg A.b) (area W) (i*6+1) := by
  have a := area_scale p (show (0:ℝ) ≤ 1 by norm_num)
  rw [mul_one] at a
  rw [a]
  have u : Charge (wallet bg A.b) (area 1) 1 := by
    refine ⟨z.large,?_⟩
    rw [pow_one]
    exact gp.phase.trans (ENNReal.ofReal_le_ofReal (wallet_mono bg A.b1))
  exact (z.pay.pow 6).mul u

lemma size_bound (m : Physical.Matches bg A A.n) (mode : Bool) :
    Bound (wallet bg A.b) (size A mode) 5 := by
  have l := wallet_mono bg A.b1
  have lb : 2 ≤ wallet bg A.b := by linarith only [gp.ready]
  have z := Bound.fixed lb (gp.m.trans l)
  have g := Bound.fixed lb (gp.field.trans l)
  have t := Bound.small lb (u₁:=2) (by norm_num)
  have f := Bound.fixed lb (u₁:=28802) (by rw [abs_of_pos (by norm_num)];linarith only [gp.ready])
  have k : Bound (wallet bg A.b) (gear A.b mode) 1 := by
    unfold gear;split;exact Bound.small lb (by norm_num);exact Bound.fixed lb ((abs_of_pos A.bp).le.trans l)
  unfold size shell
  rw [m.2.2.2.1,m.2.2.2.2.1]
  exact (((t.mul z).add g).add t).add (f.mul k)

include sheet in
lemma toll_bound (mode : Bool) :
    Charge (wallet bg A.b)
      (toll bg A.b (A.T - -a₀) (size A mode) (ordinaryCost A bg ch a₀)) 601 := by
  have l := wallet_mono bg A.b1
  have lb : 2 ≤ wallet bg A.b := by linarith only [gp.ready]
  have p := Bound.base lb
  have a := (Bound.fixed lb (gp.time.trans l)).pay
  rw [←sheet.m.2.1] at a
  have t := Bound.small lb (u₁:=2) (by norm_num)
  have bs : Bound (wallet bg A.b) (breadth bg A.b) 3 := p.pow 3
  have g := area_bound gp (show 0 ≤ size A mode by
    exact (zero_le_one.trans (gear_one A mode)).trans (shell_ge A mode)) (size_bound gp sheet.m mode)
  have v := area_bound gp (show 0 ≤ breadth bg A.b+2 by linarith only [breadth_pos bg A]) (bs.add t)
  have u : Charge (wallet bg A.b) (unit bg A.b) 120 := (p.pow 20).pay.pow 6
  have w := Bound.fixed lb (u₁:=257) (by rw [abs_of_pos (by norm_num)];linarith only [gp.ready])
  have r := Bound.fixed lb ((abs_of_nonneg unitBallVolumeR3_nonneg).le.trans (gp.vol.trans l))
  have c := ((w.mul r).mul (bs.pow 2)).pay
  apply plus_charge
  · exact ((((a.mul g).mul v).mul (t.pay.pow 6)).mul (u.pow 2)).weak (by decide)
  exact (((((density sheet gp).pay.mul a).mul c).mul g).mul u).weak (by decide)

end Mount

end
end NewtonI.Anchor
