import NewtonI.Chord.Stock

open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff Interval
namespace NewtonI.Chord
open CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section3 SimpleGraph
open CoulombR3.Section2.Sync FirstEquality Specification
open CoulombR3.Section3.Spread (cycle_rank rank_formula rank_map rising only_grow)
open VelocityTest hiding width trajectory gain gain_one gain_pos forward backward still start start' smooth atTime root_eq child
open CoulombR3.Section3.Lag (Circuit charge_pair box content box_mem box_m ball_eq box_eq sphere bounded_box slice_box update_mp patch Branches triangular)
open NewtonI.Anchor NewtonI.Lag NewtonI.Spread
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 110000
set_option maxRecDepth 5000
set_option synthInstance.maxSize 8192
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] {G D : SimpleGraph V} {n : ℕ} {N M ζ : ℝ} {w : V}
open CoulombR3.Section2.Particles CoulombR3.Section3.Coordinates PinMoment CoulombR3.Section3.Coordinates.Range Reduction.Blocks
open CoulombR3.Section3.Coordinates.Replay Repeat Reduction TreeVolume Restoration

open NewtonI.Physical NewtonI.Physical.Trial NewtonI.Timing
variable {A : Cover.Family} {P : Trial A} {H : Full A.n} {B : Coarse.Kit}
  {bg : Physical.Background} {err C₀ C a₀ d Z D₀ ε η θ : ℝ} {h₀ : 0 < err}
  {ch : FixedChoice bg err h₀} {Mp : ℕ} {K : ℝ≥0∞}
  {r : CoulombR3.Section3.Coordinates.Range}
  {q : Branch H} {J : H.coe.Subgraph} {a : Route r H} {p₁ : Seat a}
  {tree : G.IsTree} {u v y : V} {ν : V → Measure RoughPin}
  {L : RoughSpatialField} {data : RoughFieldData B.Tbar B.T}
  {R M' W s t S : ℝ} {z z' : PhasePoint}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine
variable {u₀ v₀ : a.J.verts} {t₀ : Pins.Times A.n} {z₂ : Phases (Ed a.q) × PhasePoint}
  {time₀ : TreeVolume.Times a.q} {G₀ : ℝ}
variable {pair : a.J.verts × a.J.verts}

attribute [local instance high] smulPair smulPhase
variable {y₁ y₂ v₁ v₂ : V} {j₁ j₂ : I} {p : I → RoughPin} {Z₃ : V → PhasePoint}
  {ρ ρ₀ bM H₁ D₁ δ₁ τ Δ O : ℝ} {x : V} {fixed mode : Bool}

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
open NewtonI.Speed (law Sheet)
open NewtonI.Coarse (radius₀ fixedMass)
open NewtonI.Tree.PriceData
open Pivot NewtonI.Anchor.Mount
variable {Q : Trial A} {h : Mount t₁} {b : ℝ} [Short B]

open CoulombR3.Section3.Anchor.Model (smallVelocity)
variable (sheet : Sheet Q ch Mp C₀ a₀ t₁) (gp : Stock ch a₀ A.n A.b L)
  (back : a₀ = B.Tbar) (fld : Coarse.Field A B L)

def tariff (sh : Sheet Q ch Mp C₀ a₀ t₁) : Tariff where
  extent := ceilingR (priceData A bg ch a₀)
  ceiling := fixedMass ch a₀
  fee := max (FreePin.Z 1 (radius₀ bg h₀ + 4)) (ordinaryCost A bg ch a₀)
  rpos := zero_lt_one.trans_le (Tree.ceilingR_one sh.sound)
  cap := le_max_left ..

lemma other_card (i : I) : Fintype.card (Others i) ≤ Fintype.card I :=
  Fintype.card_le_of_injective _ (Subtype.val_injective (p:=fun j => j ≠ i))

include sheet fld back in
lemma laws (size : (subgraph t₁).edgeSet.ncard ≤ seedLimit bg)
    (tags₀ : ∀ i : Core t₁.q t₁.J, i ≠ h.slot → ¬ tagged t₁.F t₁.q i.val) :
    Laws h.toFrame (tariff sheet) B (seedLimit bg+1)
      (fun j : Others h.slot => law Q ch a₀ t₁ j.val) := by
  constructor
  · exact (other_card _).trans (Speed.card_core size)
  intro j
  rw [fld.time,←back]
  have ctl := sheet.control j.val.val
  have u : j.val.val ∉ tags t₁ := fun t => tags₀ _ j.2 t.2.1
  have b : roughLimit A (priceData A bg ch a₀) t₁.q (tags t₁) (nu bg) j.val.val ≤ (tariff sheet).fee := by
    rw [roughLimit,ite_eq_right u]
    split
    · exact le_max_left ..
    exact le_max_right ..
  refine ⟨sheet.mass _,?_,ctl.symm⟩
  obtain ⟨m,prob,d⟩ := ctl.dom
  refine ⟨m,prob,d.trans ?_⟩
  intro E
  rw [smul_apply,smul_apply,smul_eq_mul,smul_eq_mul]
  exact mul_le_mul' (ENNReal.ofReal_le_ofReal b) le_rfl


end
end NewtonI.Chord


