import NewtonI.Chord.Powers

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
  {time₀ : TreeVolume.Times a.q} {G₀ : ℝ}
variable {pair : a.J.verts × a.J.verts}

attribute [local instance high] smulPair smulPhase
variable {y₁ y₂ v₁ v₂ : V} {j₁ j₂ : I} {p : I → RoughPin} {Z₃ : V → PhasePoint}
  {ρ ρ₀ bM H₁ D₁ δ₁ τ Δ O : ℝ} {x : V} {fixed mode : Bool}


open TreeVolume.Kick (cast_sub)
open CoulombR3.Section3.Anchor (Input PinsLeft Others rest merge merge_same merge_other merge_m)
variable {T a₁ F₁ d₁ d₂ p₁' m₁ τ₁ δ u₁ α₁ : ℝ}
  {i₀ : Fin A.n} {p' : I → RoughPin}
  {X : ℝ → Pair} {z₁ z₂' : R3} 
  {ν₁ : I → Measure RoughPin} {ξ : I} {c₀ t₁ t₂ : ℝ}
variable {π₀ : Pilot B n} [Short B]

namespace Pivot
variable (h : Frame D I)

variable {j : RoughPin} {π : PinsLeft h.slot} {o : Input h.slot}

variable {π₁ : Tariff} {l : ℕ} {Y : Pair} {μ : Others h.slot → Measure RoughPin} {E F : Set (Input h.slot)}
  {K₁ K₂ : ℝ≥0∞} {i₁ i₂ : Others h.slot}

def fieldZone (B : Coarse.Kit) (π₀ : Pilot B n) (L : RoughSpatialField) (mode : Bool) (W : ℝ) (v x y : V) :=
  watch h B π₀ L mode W (gap n) (gap n ^ 2) (3*broad n) v x y ∪
    watch h B π₀ L mode W (gap n) (delay n) (3*thin n) v x y

def zone (B : Coarse.Kit) (π₀ : Pilot B n) (L : RoughSpatialField) (mode : Bool) (W : ℝ) :=
  remove h (gap n) (floorV n) ∪ ⋃ v, ⋃ x, ⋃ y, fieldZone h B π₀ L mode W v x y

def estimate (π₁ : Tariff) (B : Coarse.Kit) (W : ℝ) (l : ℕ) :=
  (l:ℝ≥0∞) * (speedFee π₁ B l + ((l+2:ℕ):ℝ≥0∞)*windowsFee π₁ B l) +
    l * (l * (l * (slide π₁ B W l * 3 + slide π₁ B W l * 3)))

lemma zone_paid (law : Laws h π₁ B l μ) (card : Fintype.card V ≤ l)
    (field : RoughShortField L B.Tbar B.T) (t : Tight B L n) (pw : 0 ≤ W) :
    Paid h μ (estimate π₁ B W l * power n (-(1/1000)))
      (zone h B π₀ L mode W) := by
  have pn := zero_lt_one.trans_le t.pn
  obtain ⟨s,u,b,d⟩ := t.loss
  have z (v x y : V) :
      Paid h μ ((slide π₁ B W l * 3 + slide π₁ B W l * 3)*power n (-(1/1000)))
        (fieldZone h B π₀ L mode W v x y) := by
    rw [add_mul,mul_assoc]
    exact Paid.union h (Paid.mono h (paid_watch h law pn field t.fine pw
      (by unfold broad;positivity) t.b v x y) (mul_le_mul' le_rfl b))
      (Paid.mono h (paid_watch h law pn field t.fine pw
      (by unfold thin;positivity) t.t v x y) (mul_le_mul' le_rfl d))
  unfold estimate
  rw [add_mul,mul_assoc,mul_assoc (l:ℝ≥0∞) _ (power ..),mul_assoc (l:ℝ≥0∞) _ (power ..),
    mul_assoc (l:ℝ≥0∞) _ (power ..)]
  refine Paid.union h ?_ (Paid.join h card fun v => Paid.join h card fun x =>
    Paid.join h card (z v x))
  rw [add_mul,mul_assoc ((l+2:ℕ):ℝ≥0∞)]
  exact Paid.mono h (remove_paid h law (by unfold floorV;positivity)) (mul_le_mul' le_rfl
    (add_le_add (mul_le_mul' le_rfl s) (mul_le_mul' le_rfl (mul_le_mul' le_rfl u))))
end Pivot

end
end NewtonI.Chord
