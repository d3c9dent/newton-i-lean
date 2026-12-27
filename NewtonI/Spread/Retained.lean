import NewtonI.Spread.Aligned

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

lemma forest_high (a : Playback P bg (decode t₁) t₁.q.order.moves)
    {i j : H.verts} (edge : H.coe.Adj i j)
    (big : P.N^Seed.rate bg t₁.cut < P.eventW (embedEdge H s(i,j)))
    (no : ¬ t₁.q.tree.Adj i j) : t₁.q.order.forest.Reachable i j := by
  have r : s(i,j) ∈ (decode t₁).L := by
    by_contra x
    have e : (decode t₁).U.Adj i j := deleteEdges_adj.mpr ⟨edge,x⟩
    rw [←(Seed.frame t₁).forest] at e
    exact no (t₁.sub e)
  have out : s(i,j) ∈ covered t₁.q.order.moves :=
    Classical.byContradiction fun h => big.not_ge (a.full (atRate t₁) r h)
  have bd := (rate_band bg t₁.cut).1
  have small (j : ℕ) (hj : j < t₁.q.order.moves.length) :
      (pinRates P bg (decode t₁)).lo j ≤ P.N^Seed.rate bg t₁.cut ∧
      (pinRates P bg (decode t₁)).hi j ≤ P.N^Seed.rate bg t₁.cut := by
    have k := PinLedger.slot_count ((hj.trans_le a.short).trans a.valid.2.2.2.2.2.1)
    have lo := ((pinLimits bg).tests t₁.i a.valid.1 j k).1
    exact ⟨Real.rpow_le_rpow_of_exponent_le P.one
      (show -pinA bg t₁.i j ≤ Seed.rate bg t₁.cut by linarith only [lo,Restore.bPlus_pos bg,bd]),
      Real.rpow_le_rpow_of_exponent_le P.one ((Restore.pinB_le bg t₁.i j).trans bd)⟩
  have book := (a.ledger (u:=fun _ => 0) (t₀:=fun _ => 0)).1
  obtain ⟨_,_,v,_,k⟩ := group_of_high book out big small
  apply CoulombR3.Section3.Coordinates.around v.loop v.mem
  intro c d m ne
  have w := a.valid.2.2.2.2.2.2.2.2.2.2.2.1
  have u : (decode t₁).U.Adj c d := w (k (Finset.mem_erase.mpr ⟨ne,m⟩))
  rw [←(Seed.frame t₁).forest] at u
  exact u.reachable

lemma lost_small (a : Playback P bg (decode t₁) t₁.q.order.moves)
    (g : loose t₁ w₀) {j : Ed t₁.q}
    (m : OnPath t₁.tree w₀.1.val w₀.2.val j) (no : lost t₁.q j) :
    P.eventW (side t₁ w₀) ≤ P.N^Seed.rate bg t₁.cut := by
  by_contra! v
  have h := forest_high a (t₁.J.adj_sub g.1) v g.2
  let p := h.some
  have b : p.bypass.mapLe t₁.sub = treePath _ t₁.tree w₀.1.val w₀.2.val :=
    eq_treePath_of_isPath _ t₁.tree (p.bypass_isPath.mapLe _)
  unfold OnPath at m
  rw [←b,Walk.edges_mapLe_eq_edges] at m
  exact no (p.bypass.edges_subset_edgeSet m)

end
end NewtonI.Spread
