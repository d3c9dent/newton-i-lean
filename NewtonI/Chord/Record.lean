import NewtonI.Chord.Actual
import NewtonI.Chord.Contact
import NewtonI.Chord.Indicator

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

open Pivot NewtonI.Anchor.Mount
namespace Actual
variable {h : Mount t₁} {y : Input h.slot} [Short B]
  (pic : Picture P ch Mp C₀ C a₀ t₁ m₀ r₁ tm z₀) (att : h.Attached e)
  (o : Only P (subgraph t₁) e) (g : Ready bg P)
  (mild : Mild P e fixed) (pr : A.H = bg.H) (fld : Coarse.Field A B L) (back : a₀ = B.Tbar)
  (nest : Nested t₁) (loc : Local tm)
  (cert : h.Witness B fixed L P mode (focus t₁.J z₀).1 y)

  (mtch : Physical.Matches bg A A.n) (tr : P.traceSize) (li : P.light)
  {C₁ k₀ : ℝ} (f₁ : Rates k₀ W C₁ H₁ P.N) (cl : Clear h.toFrame (gap P.N) (floorV P.N) y)
  {a₂ : t₁.J.verts × t₁.J.verts}

  (paid : Rates (L.bound+A.D.B.Emax) (reach A L fixed) (breadth bg A.b) (breadth bg A.b) P.N)
  (tg : Tight B L A.n)
  (band : ¬h.slow → Booked P bg e (z₀.1 h.slot.val).1)
  (miss : loose t₁ a₂) (vis : Visible h P a₂)

def fly (fld : Coarse.Field A B L) (tg : Tight B L A.n) (bg : Physical.Background)
    (err : ℝ) (fixed : Bool) : Pilot B A.n where
  space := A
  count := rfl
  time := fld.time.symm
  D₀ := cutDepth A bg err
  fixed := fixed
  safe := by
    have p := zero_lt_one.trans_le tg.pn
    unfold Anchor.radius cutDepth
    split <;> positivity

include pic att o g fld back cert mtch tr li paid band miss vis in
lemma admits :
    y ∈ zone h.toFrame B (fly fld tg bg err fixed) L mode (reach A L fixed) := by
  obtain ⟨t,ht,dist⟩ := P.present g.stop tr vis.edge
  have m := touched paid dist (current g cert a₂.1 ht) (current g cert a₂.2 ht)
  refine capture (π₀:=fly fld tg bg err fixed) (x:=a₂.1) (y:=a₂.2) (o:=y) (mode:=mode)
    (Q:=P.G.Q e) (T:=P.P.s) (t:=t) h.toFrame paid m ht miss.1.ne (fun j => miss.2 j.2) tg ?_
  intro clean
  exact ⟨actual pic att o g fld back cert mtch tr li paid clean band,
    fun tri => sound pic att o g fld back cert paid clean (fun a => miss.2 (a miss.1)) tri.1 (vis.left tri),
    fun tri => sound pic att o g fld back cert paid clean (fun a => miss.2 (a miss.1)) tri.1 (vis.right tri)⟩
end Actual

end
end NewtonI.Chord

