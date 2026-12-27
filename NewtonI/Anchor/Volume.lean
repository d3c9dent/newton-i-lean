import NewtonI.Anchor.Payment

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

def remainder (h : Mount t₁) (Q : Trial A) (ch : FixedChoice bg err h₀) (a : ℝ) :=
  rest (law Q ch a t₁) h.slot

def costed (h : Mount t₁) (Q : Trial A) (ch : FixedChoice bg err h₀) (a : ℝ) (K : ℝ≥0∞)
    (test : Input h.slot → ℝ≥0∞) :=
  ∀ j x, (∫⁻ p, test (j,x,p) ∂h.remainder Q ch a) ≤ K

lemma paid_slow (s₁ : h.slow) :
    law Q ch a₀ t₁ h.slot = volume.withDensity (slowPin a₀ A.T A.n (nu bg) (Tree.stretch A)) := by
  obtain ⟨i,y,no⟩ := t₁.kept _ s₁
  have t : ¬lost t₁.q h.slot.val := by rw [←label_injective _ y];exact no
  have b : h.slot.val ∈ tagsFor t₁ ∅ := ⟨t,s₁,Set.notMem_empty _⟩
  simp only [Speed.law,Tree.laws,Seed.fees,Tree.defaultPrices,pinLaw,Tree.planPrice,ite_eq_left b]
  rfl

def ordinaryCost (A : Cover.Family) (bg : Physical.Background) {h₀ : 0 < err}
    (ch : FixedChoice bg err h₀) (a : ℝ) := roughCost (priceData A bg ch a) (capD A)

lemma velocity_cost {c₁ c₂ R₁ Y : ℝ} {m : Measure RoughPin}
    (ctl : TreeVolume.Control a₀ t R₁ c₁ c₂ m) (rp : 0 < R₁) (yp : 0 < Y) :
    m (smallVelocity Y) ≤ ENNReal.ofReal c₂ * ENNReal.ofReal (t - -a₀) *
      ENNReal.ofReal (257 * unitBallVolumeR3 * Y^2) := by
  obtain ⟨d',i,v⟩ := ctl.dom
  apply rough_ordinary_pin_fiber rp _ _ v (smallVelocity_m _)
  intro t ht x
  have eq : {u | (t,x,u) ∈ smallVelocity Y} = Metric.closedBall (0 : R3) Y := by
    ext u; simp [smallVelocity]
  rw [eq]
  exact roughPinVelocityLaw_ball _ _ yp
include sheet in
lemma ordinary (m : ¬tagged t₁.F t₁.q j.val) (firm : ¬lost t₁.q j.val) :
    TreeVolume.Control a₀ A.T (ceilingR (priceData A bg ch a₀))
      (massLimit A (priceData A bg ch a₀) t₁.q (tags t₁) (nu bg) j.val)
      (ordinaryCost A bg ch a₀) (law Q ch a₀ t₁ j) := by
  have u : j.val ∉ tags t₁ := fun p => m p.2.1
  have a := sheet.control j.val
  rw [roughLimit,ite_eq_right u,ite_eq_right firm] at a
  exact a

include sheet in
theorem l_anchorvolume [Short B] (low : (A.n:ℝ)^(-(1/3:ℝ)) ≤ M)
    (firm : ¬lost t₁.q h.slot.val)
    (pay : h.costed Q ch a₀ K test) (mt : Measurable test) :
    localCost Q ch a₀ t₁ (h.bill tm B fixed L M test mt) ≤
      invoice bg A.b (A.T - -a₀) (size A fixed) (ordinaryCost A bg ch a₀) A.n h.mark M K := by
  let ν' := law Q ch a₀ t₁
  have pn : 1 ≤ (A.n:ℝ) := Q.one
  letI : ∀ j, IsFiniteMeasure (ν' j) := sheet.fin
  change (∫⁻ p, h.bill tm B fixed L M test mt p ∂((Measure.pi ν').prod volume)) ≤ _
  unfold bill mark
  by_cases z : h.slow
  · rw [ite_eq_left z,decide_eq_true z]
    exact (slowBill_cost (h.model tm B fixed L true test mt) (ν₁:=ν') (K:=K)
      (paid_slow z) pay _ _ _ _).trans (slow_payment pn A.b1 bg low)
  rw [ite_eq_right z,decide_eq_false z]
  have mp := (Real.rpow_pos_of_pos Q.nn _).trans_le low
  have m := velocity_cost (ordinary sheet z firm) (zero_lt_one.trans_le (Tree.ceilingR_one sheet.sound))
    (mul_pos (breadth_pos bg A) mp)
  exact (fastBill_cost h.geometry (h.model tm B fixed L false test mt)
    (ν₁:=ν') (K:=K) m pay _ _ _).trans (fast_payment pn A.b1 bg low)

end Mount

end
end NewtonI.Anchor


