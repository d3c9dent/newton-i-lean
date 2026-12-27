import NewtonI.Spread.Traverse
import NewtonI.Spread.Retained
import NewtonI.Spread.Cable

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


open NewtonI.Seed NewtonI.Coordinates
open NewtonI.Speed (pins height prev)
open NewtonI.Coarse (vector errAt phaseAt)
variable {t₁ : Pass bg h₀ H} {tm : Timer t₁} {z₀ : TreeVolume.Config (Ed t₁.q)}
  {m₀ : Badge A t₁} {r₁ : Bid A t₁.q} {u₀ v₀ : t₁.J.verts}
open NewtonI.Physical.PinLedger
variable {w₀ : t₁.J.verts × t₁.J.verts}

variable (b : Aligned P tm B L z₀) (play : Playback P bg (decode t₁) t₁.q.order.moves)
  (g : loose t₁ w₀) (eq : project t₁.q t₀ = observedTimes z₀.1)

def deviation (P : Trial A) (tm : Timer t₁) (B : Coarse.Kit) (L : RoughSpatialField)
    (z₀ : TreeVolume.Config (Ed t₁.q)) (u : t₁.J.verts) :=
  sep P (code t₁ u) (leg tm B L z₀ u)

def BridgeRoom (P : Trial A) (t : Pass bg h₀ H) (w : t.J.verts × t.J.verts) (W : ℝ) :=
  0 < insideCost t.q t.J → P.eventW (side t w) ≤ P.N^Seed.rate bg t.cut →
    2*Tree.rad H (Seed.rate bg t.cut) ≤ W

lemma positive_inside {j : Core t₁.q t₁.J} (u : lost t₁.q j.val) :
    0 < insideCost t₁.q t₁.J :=
  Finset.card_pos.mpr ⟨j.val,Finset.mem_filter.mpr ⟨Finset.mem_univ _,u,j.property⟩⟩

lemma wave_eq :
    wave P t₁ w₀ s = phaseAt P (code t₁ w₀.1) s - phaseAt P (code t₁ w₀.2) s := by
  rw [wave,Restore.segment,phaseAt,phaseAt,Kick.cast_sub]

include b play g eq
lemma discrepancy_at (room : BridgeRoom P t₁ w₀ W) (wn : 0 ≤ W)
    (y : t₁.J.verts) (h : 0 < height t₁ y)
    (m : s(y,prev t₁ y h) ∈ (treePath _ t₁.twigs w₀.1 w₀.2).edges) :
    ∃ s ∈ Icc (-B.Tbar) P.P.s, |t₀ (side t₁ w₀)-s| ≤ spread t₁ t₀ w₀ ∧
      ‖deviation P tm B L z₀ y s -
        deviation P tm B L z₀ (prev t₁ y h) s‖ ≤ W := by
  obtain ⟨j,e,f⟩ := points t₁ y h
  let v := prev t₁ y h
  have k : OnPath t₁.tree w₀.1.val w₀.2.val j.val := by
    unfold OnPath
    rw [←map_twig t₁.tree t₁.twigs,Walk.edges_map]
    exact List.mem_map.mpr ⟨_,m,by rw [t₁.turn.names,e,f];rfl⟩
  refine ⟨_,b.clocks j.val,?_,?_⟩
  · have mid : s(y,v) ∈ ringOf t₁.twigs s(w₀.1,w₀.2) :=
      by rw [ring_mk]; exact Finset.mem_insert_of_mem (List.mem_toFinset.mpr m)
    have n₁ : (z₀.1 j.val).1 = localTime t₁ t₀ s(y,v) := by
      change observedTimes z₀.1 j.val = _
      rw [←eq]
      unfold TreeVolume.project TreeVolume.label
      rw [Function.comp_apply,t₁.turn.names,e,f]
      rfl
    rw [n₁]
    exact exceeds (t:=localTime t₁ t₀) (self_mem ..) mid
  unfold deviation sep
  rw [sub_sub_sub_comm,b.adjacent y h e,phaseAt,phaseAt,←Kick.cast_sub]
  have p := b.edge j
  rw [Tree.actual,e,f] at p
  refine p.trans ?_
  split
  next d => exact room (positive_inside (t₁:=t₁) (j:=j) d) (lost_small play g k d)
  exact wn


end
end NewtonI.Spread


