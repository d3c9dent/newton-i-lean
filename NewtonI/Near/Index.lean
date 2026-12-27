import NewtonI.Near.Book

open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff Interval
namespace NewtonI.Near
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

open NewtonI.Speed (Sheet Clear)
open NewtonI.Chord (Stock)
variable {Q : Trial A} {k : ℕ} {E : Set (Tree.Sample A.n)}
 {h : Mount t₁} {j : Core t₁.q t₁.J} {ℓ : ℝ}

open NewtonI.Chord.Pivot (Tight)
open NewtonI.Chord (Stock indicator indicator_m)
variable [Short B]
variable (ctx : Context X E ch Mp C₀ C a₀ B L)

/-- Two vertex numbers specify the oriented pair, even for a noncanonical orientation. -/
abbrev Couple (bg : Physical.Background) := Speed.Marker bg × Speed.Marker bg

def pick (t : Pass bg h₀ H) (v : Couple bg) : Option (Mount t) :=
  if m : ∃ h : Mount t, h.left = Speed.vertex t v.1 ∧ h.right = Speed.vertex t v.2 then
    some m.choose else none

lemma pick_pair (att : h.Attached e) (size : (subgraph t₁).edgeSet.ncard ≤ seedLimit bg) :
    ∃ v h', pick t₁ v = some h' ∧ h'.Attached e := by
  obtain ⟨i,x⟩ := Speed.find_vertex size h.left
  obtain ⟨j,y⟩ := Speed.find_vertex size h.right
  have a : ∃ h' : Mount t₁, h'.left = Speed.vertex t₁ i ∧ h'.right = Speed.vertex t₁ j :=
    ⟨h,x.symm,y.symm⟩
  refine ⟨(i,j),a.choose,?_,?_⟩
  · unfold pick;dsimp only;rw [dite_eq_left a]
  rw [Mount.Attached,a.choose_spec.1,a.choose_spec.2,x,y]
  exact att

abbrev Keys (bg : Physical.Background) := Option (Fin (Speed.bins bg) × Couple bg)
def count (bg : Physical.Background) := Fintype.card (Keys bg)

def row (b : Stop.Known X (qChoice bg err h₀) σ) (t : Pass bg h₀ H) : Keys bg → Bid A t.q
  | none => dual X t
  | some (i,x) => match pick t x with
    | none => dead X t
    | some h => bid b h (Speed.exponent bg i)

def board (b : Stop.Known X (qChoice bg err h₀) σ) : Menu A bg h₀ (count bg) :=
  fun _ t j => row b t ((Fintype.equivFin _).symm j)

lemma board_has (b : Stop.Known X (qChoice bg err h₀) σ) (t : Pass bg h₀ H)
    (i : Keys bg) : board b H t (Fintype.equivFin _ i) = row b t i := by
  simp only [board,Equiv.symm_apply_apply]

include ctx in
lemma board_ok (b : Stop.Known X (qChoice bg err h₀) σ) (t : Pass bg h₀ H)
    (j : Fin (count bg)) (d : Badge A t) :
    Sourced X ch Mp C₀ C a₀ t d (board b H t j) := by
  unfold board
  generalize (Fintype.equivFin (Keys bg)).symm j = v
  rcases v with _|⟨i,x⟩
  · exact dual_ok ctx t d
  rw [row]
  cases k : pick t x with
  | none => exact dead_priced ctx.venue ctx.equip.fine
  | some h => exact one_ok ctx _ _ _

end
end NewtonI.Near
