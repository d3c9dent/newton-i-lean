import NewtonI.Chord.Scales
import NewtonI.Anchor.Locations
import NewtonI.Retry.Gate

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

def ClearPin (P : Trial A) (i : Core t₁.q t₁.J) :=
  P.N^(-alpha0) ≤ P.eventW (label t₁.q i.val)
structure Visible (h : Mount t₁) (P : Trial A) (w : t₁.J.verts × t₁.J.verts) : Prop where
  edge : Coarse.Live P (code t₁ w.1) (code t₁ w.2)
  left : Triangle h.toFrame w.1 w.2 → ClearPin (t₁:=t₁) P (h.idx w.1)
  right : Triangle h.toFrame w.2 w.1 → ClearPin (t₁:=t₁) P (h.idx w.2)

lemma visible_of_all (all : ∀ i ∈ (subgraph t₁).edgeSet, P.N^(-alpha0) ≤ P.eventW i)
    (miss : loose t₁ a₂) : Visible h P a₂ := by
  have g (i : Core t₁.q t₁.J) : ClearPin (t₁:=t₁) P i :=
    all _ (by rw [subgraph,Subgraph.edgeSet_map];exact ⟨_,i.2,rfl⟩)
  have ne : code t₁ a₂.1 ≠ code t₁ a₂.2 := fun e => miss.1.ne (Subtype.ext (Subtype.ext e))
  refine ⟨?_,fun _ => g _,fun _ => g _⟩
  unfold Coarse.Live
  rw [←P.event_pair ne]
  exact all _ (by rw [subgraph,Subgraph.edgeSet_map]; exact ⟨s(a₂.1.val,a₂.2.val),miss.1,rfl⟩)

include pic att o g fld back cert f₁ cl in
lemma sound (cycle : ¬InternallyTree t₁) {x : t₁.J.verts} (free : h.free x) (p₀ : ClearPin (t₁:=t₁) P (h.idx x)) :
    Sound h.toFrame P.P.s P.N (h.bundle y) x := by
  let i := h.idx x
  have m : i ≠ h.slot := idx_ne h.toFrame free
  change (h.bundle y i).1 ∈ Icc 0 P.P.s ∧ ‖(h.bundle y i).2.1‖ ≤ thin P.N
  have a₁ := cl.2 i m
  have t : h.bundle y i = z₀.1 i.val :=
    (merge_other _ _ _ ⟨i,m⟩).trans (cert.others ⟨i,m⟩)
  rw [t] at a₁ ⊢
  obtain ⟨dt,v⟩ := Mount.close pic att o g.toStable fld back i m
  unfold VelocityTest.code at v
  rw [h.old_child,h.old_father,phaseAt,phaseAt,←TreeVolume.Kick.cast_sub] at v
  have u := Pivot.wire f₁ t₁.turn (observedTimes z₀.1) i.val (z:=(z₀.1 i.val).2) a₁.1 a₁.2.1
    (Tree.edge_horizon (Seed.frame t₁) pic.seen.ready i.val) v p₀
    (edgeException_point P _ ((pic.reg.good i.val).resolve_right (fun a => cycle a.1)))
  exact ⟨⟨u.1,dt.2⟩,u.2⟩
end Actual

end
end NewtonI.Chord


