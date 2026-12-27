import NewtonI.Anchor.Major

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
variable {b d₁ : ℝ} (pn : 1 ≤ (n:ℝ)) (bw : 1 ≤ b)

def unit (bg : Physical.Background) (b : ℝ) := ENNReal.ofReal (wallet bg b^20)^6
def loss (bg : Physical.Background) (mode : Bool) := if mode then 60*nu bg else 0
def slowRate (bg : Physical.Background) (b d W : ℝ) :=
  ENNReal.ofReal d * area W * area (breadth bg b+2) *
    ENNReal.ofReal 2 ^ 6 * (unit bg b)^2
def fastRate (bg : Physical.Background) (b d W D₁ : ℝ) :=
  ENNReal.ofReal D₁ * ENNReal.ofReal d *
    ENNReal.ofReal (257 * unitBallVolumeR3 * breadth bg b ^ 2) * area W * unit bg b
def toll (bg : Physical.Background) (b d W D₁ : ℝ) :=
  slowRate bg b d W + fastRate bg b d W D₁
def invoice (bg : Physical.Background) (b d W D₁ : ℝ) (n : ℕ) (mode : Bool) (M : ℝ) (K : ℝ≥0∞) :=
  toll bg b d W D₁ * (power n (loss bg mode) * ENNReal.ofReal M ^ 2) * K

variable (bg : Physical.Background)
include pn bw
lemma fast_area : area (price bg b n false) =
    unit bg b * area (primary n) := by
  have f := zero_le_one.trans (one_le_pow₀ (bw.trans (wallet_mono bg bw)) (n:=20))
  rw [price,factor,extra,ite_eq_right (by decide),mul_one,
    area_scale f (show 0 ≤ primary n from Real.rpow_nonneg (zero_le_one.trans pn) _)]
  rfl

lemma slow_area : area (price bg b n true) =
    unit bg b * power n (18*nu bg) * area (primary n) := by
  have f := zero_le_one.trans (one_le_pow₀ (bw.trans (wallet_mono bg bw)) (n:=20))
  have p := zero_lt_one.trans_le pn
  rw [price,factor,extra,ite_eq_left rfl,area_scale
    (mul_nonneg f (show 0 ≤ bonus bg n from Real.rpow_nonneg p.le _))
      (show 0 ≤ primary n from Real.rpow_nonneg p.le _), ENNReal.ofReal_mul f,mul_pow]
  change _ * power n (3*nu bg) ^ 6 * _ = _
  rw [←power_times,show 3*nu bg*(↑(6:ℕ):ℝ) = 18*nu bg by push_cast;ring]
  rfl

lemma width_area : area (widthSlow bg b n) =
    power n (-2+6*nu bg)*area (breadth bg b+2) := by
  have p := zero_lt_one.trans_le pn
  have q : 0 ≤ breadth bg b := pow_nonneg (zero_le_one.trans (bw.trans (wallet_mono bg bw))) _
  rw [widthSlow,mul_comm,area_scale (Real.rpow_nonneg p.le _) (by linarith)]
  change power n (-(1/3:ℝ)+nu bg)^6 * _ = _
  rw [←power_times,show (-(1/3:ℝ)+nu bg)*(↑(6:ℕ):ℝ) = -2+6*nu bg by push_cast;ring]
end Mount

end
end NewtonI.Anchor
