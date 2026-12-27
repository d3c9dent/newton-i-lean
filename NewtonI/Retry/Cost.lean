import NewtonI.Retry.Charge
import NewtonI.Retry.Ranks

open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal Sym2
namespace NewtonI.Retry
open CoulombR3.Section1 CoulombR3.Section2 SimpleGraph CoulombR3.Section3
open NewtonI.Particles Physical Physical.Trial Timing
noncomputable section
set_option maxHeartbeats 1650000
set_option synthInstance.maxHeartbeats 110000
set_option maxRecDepth 5000
set_option synthInstance.maxSize 8192
open CoulombR3.Section3.Coordinates NewtonI.Coordinates Physical.PinLedger Physical.SyncPin
open CoulombR3.Section3.Coordinates.Range
open CoulombR3.Section2.Sync Reduction Reduction.Blocks Replay TreeVolume NewtonI.Tree FirstEquality
attribute [local instance high] Replay.liveEq
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine Sync.size
variable {A : Cover.Family} {P Q : Trial A} {bg : Physical.Background}
  {err C₀ a C D G c B : ℝ} {h₀ : 0 < err} {ch : FixedChoice bg err h₀}
  {n k Mp g : ℕ} {H : Full A.n} {p : PinLedger.Plan H} {q : Branch H}
   {t₀ : H.verts → ℝ}
   {o : Orientation q} {use : Set (Ed q)}
open Pair hiding power
open Weights Passage NewtonI.Plain
open scoped NewtonI.Descent
variable {e : Edge A.n} {i : Ed q}
  {X : Sample A.n → Trial A} {E : Set (Sample A.n)} {δ : ℝ} {σ : Arc.Parameters}
open NewtonI.Seed
open NewtonI.Speed

variable {I J : Full A.n} {t : Pass bg h₀ H} {d : Badge A t}
variable {v₁ : TreeVolume.Times t.q} {e₁ : Sym2 t.J.verts}
open Specification (Route delta extra inverseTree inflate)
variable {y : Sample A.n} {U : Set (Pins.Times A.n)}
variable {r : Bid A t.q} {tm : Timer t}
variable {Z : Set (TreeVolume.Config (Ed t.q))} {z : TreeVolume.Config (Ed t.q)}
open Coarse
open FirstEquality (power)
open Specification (focus Core focus_meas slicePins combine project_combine PinsOut PinsIn extendIn)
variable {F : NewtonBackground} {J₀ : ℝ≥0∞}

open VelocityTest (keptSet Two upEdge downEdge imageEdge sub_product)
variable {e₀ f : PairId A.n} {M x ζ ρ h : ℝ}
open VelocityTest (code code_mem place)
variable {i₀ i₁ : Fin A.n} {r₀ s W : ℝ}
variable {P₁ : Trial A} {z' : TreeVolume.Config (Ed t.q)}
  {u v y₁ : t.J.verts}
open Specification (twig)
variable {b b' : t.J.verts → RoughPin} {z₀ : PhasePoint}
open Specification (replant_at)
variable {S : Set (Inside t)} {j : Core t.q t.J}
open NewtonI.Tree.PriceData
open VelocityTest (many)
variable {K : ℝ≥0∞}
open Specification (insideCost)
variable {test : Trial A → Prop} {b₀ : Stop.Known X (qChoice bg err h₀) σ}
variable {menu : Menu A bg h₀ k}
variable {f₁ : Edge A.n} {R : ℝ}
variable {j₀ : ℕ}
open Specification (closed shrink twig_dist twig_parent twig_child shrink_matches)
variable {L : RoughSpatialField} {kit : Kit} {graph : SimpleGraph t.J.verts}
  {data : RoughFieldData kit.Tbar kit.T} {marks : Finset (Ed t.q)}

def factor := 8 * (257*unitBallVolumeR3) * (4/(14/15))^2 * 4
def coefficient (bg : Background) (a : ℝ) :=
  max 1 (ENNReal.ofReal (bg.T + a) * ENNReal.ofReal factor)
def due (ch : FixedChoice bg err h₀) (a C₀ : ℝ) :=
  boxFee bg h₀ C₀ * (coefficient bg a * bundle ch a)

lemma due_fin (ch : FixedChoice bg err h₀) (a C₀ : ℝ) : due ch a C₀ ≠ ⊤ :=
  ENNReal.mul_ne_top (box_fee_lt bg h₀ C₀)
    (ENNReal.mul_ne_top (max_lt ENNReal.one_lt_top
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top).lt_top).ne
      (bundle_fin ch a))

lemma due_eventual (ch : FixedChoice bg err h₀) (a C₀ : ℝ) :
    ∀ᶠ n : ℕ in atTop, due ch a C₀ ≤ power n (seedTau bg) := by
  filter_upwards [((tendsto_rpow_atTop (seedTau_pos bg)).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop
    (due ch a C₀).toReal] with n h
  exact (ENNReal.ofReal_toReal (due_fin ch a C₀)).ge.trans (ENNReal.ofReal_le_ofReal h)

def extraPower : ℝ := 2/100000000 - 7/100
lemma unit_factor (kit : Kit) : unit kit * 4 ≤ factor * kit.C^2 := by
  have h := unitBallVolumeR3_nonneg
  have a : (2+2*kit.C)/(14/15) ≤ 4/(14/15)*kit.C := by linarith only [kit.bound]
  have c := kit.pos
  have b := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) a 2)
    (show 0 ≤ 8 * (257*unitBallVolumeR3) by positivity)
  refine (mul_le_mul_of_nonneg_right b (by norm_num : (0:ℝ) ≤ 4)).trans_eq ?_
  unfold factor; ring

lemma cost_paid (p : 0 < (n:ℝ)) (eq : kit.C = Rough.cap n) :
    cost kit n ≤ ENNReal.ofReal factor * power n extraPower := by
  have a : 0 ≤ factor := by unfold factor;have := unitBallVolumeR3_nonneg; positivity
  rw [power,←ENNReal.ofReal_mul a,cost,step,lag,TreeVolume.allowance,mul_div_assoc,←mul_assoc,
      ←Real.rpow_sub p]
  apply ENNReal.ofReal_le_ofReal
  refine (mul_le_mul_of_nonneg_right (unit_factor kit) (Real.rpow_pos_of_pos p _).le).trans_eq ?_
  rw [eq,Rough.cap,←Real.rpow_mul_natCast p.le,mul_assoc,←Real.rpow_add p]
  norm_num [extraPower]

lemma cost_net (p : 1 ≤ (n:ℝ)) (h : kit.T = bg.T) (eq : kit.C = Rough.cap n) :
    power n (300*nu bg) * ENNReal.ofReal (kit.T+kit.Tbar) * cost kit n ≤
      coefficient bg kit.Tbar * power n (-(1/20:ℝ)) := by
  have np := zero_lt_one.trans_le p
  refine (mul_le_mul_right (cost_paid np eq) _).trans ?_
  rw [h]
  have d := (mul_le_mul' (show ENNReal.ofReal (bg.T + kit.Tbar) * ENNReal.ofReal factor ≤
    coefficient bg kit.Tbar from le_max_right ..)
    (power_le p (show 300*nu bg + extraPower ≤ -(1/20:ℝ) from by
      unfold extraPower; linarith only [(reserves bg).1])))
  rw [power_plus np] at d
  exact le_trans (le_of_eq (by ac_rfl)) d


end
end NewtonI.Retry
