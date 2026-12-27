import NewtonI.Interval.Resample
import NewtonI.Interval.Direct

open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff Interval
namespace NewtonI.Interval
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

open NewtonI.Physical.PinLedger
variable {p : LocalTestParams} {s₁ s₂ : ℝ} {i : ℕ}
open NewtonI.Weights NewtonI.Physical.Prefix
variable (hit : Hit P bg p e s₁ s₂) (adj : e.Adj f)
  {E₀ : Set ℝ}

open CoulombR3.Section3.WindowTest (never_cross unlocked)
open CoulombR3.Section3.Coordinates.Tree
variable (rk : graphNullity (subgraph t₁).coe = 0)
  {j₀ k₀ : Core t₁.q t₁.J}
  {v₃ : TreeVolume.Times t₁.q}
  {t₃ : Pins.Times A.n}

open NewtonI.Physical.SyncPin NewtonI.Tree NewtonI.Plain
open CoulombR3.Section3.Pins (Accurate admissible variationCap Tracks restamp)
variable {pr : P.Prescribed Mp}

variable (root : t₁.turn.father j₀.val = t₁.ξ.val)
variable [Short B] (ctx : Near.Context X E ch Mp C₀ C a₀ B L)

include rk in
lemma father (el : TreeVolume.label t₁.q j₀.val = key e)
    (place : t₁.ξ.val.val = e.l) : t₁.turn.father j₀.val = t₁.ξ.val := by
  rw [TreeVolume.label,t₁.turn.names] at el
  rcases Sym2.eq_iff.mp el with h|h
  · have eq : t₁.turn.child j₀.val = t₁.origin := by
      rw [Route.origin,t₁.fixed ((rank_map _ t₁.conn).trans rk)]
      exact Subtype.ext (h.1.trans place.symm)
    exact False.elim (t₁.away.ne _ eq)
  exact Subtype.ext (h.2.trans place.symm)

include rk root in
lemma fit (v : TreeVolume.Times t₁.q) :
    anchorsFit t₁.turn {j₀.val} v (layout (atEdge t₁ j₀) v) := by
  have e : layout (atEdge t₁ j₀) v = Seed.grid t₁.q v ((atEdge t₁ j₀).atRoot v) := by
    unfold layout lay gaugeAt roots NewtonI.Coordinates.blank Seed.grid Order.blank
    rw [(Seed.frame t₁).forest,(Seed.frame t₁).pair,(Seed.frame t₁).root]
  rw [e]
  rintro j (rfl : j = j₀.val) mark
  let u := (atEdge t₁ j₀).atRoot v
  let c := Seed.grid t₁.q v u
  have bs : CoulombR3.Section3.Coordinates.Tree.Basis c t₁.q.order.forest t₁.q.order.R t₁.q.order.z
      (Tree.pad t₁.q v) (setRoot t₁.q.order.blank t₁.q.order.R t₁.q.order.moves (Tree.pad t₁.q v) u) :=
    CoulombR3.Section3.Coordinates.Tree.basis t₁.sound.ac t₁.sound.assign t₁.sound.sub t₁.sound.mt _ _
  have rp : c.parent t₁.ξ.val = none :=
    bs.root_iff.mpr (t₁.fixed ((rank_map _ t₁.conn).trans rk))
  rw [t₁.turn.names,root] at mark
  have m : t₁.q.order.R.Adj (t₁.turn.child j₀.val) t₁.ξ.val := mark
  have pp : c.parent (t₁.turn.child j₀.val) = some t₁.ξ.val :=
    (bs.join (bs.sub m)).resolve_right (by rw [rp]; simp)
  change c.anchor _ = _
  rw [Layout.anchor,bs.pair_time pp m,Layout.anchor,bs.root_time rp,setRoot,unlocked rk t₁.ξ.property]
  simp [u,atEdge]

open CoulombR3.Section3.Anchor.Model (smallVelocity)
open NewtonI.Anchor.Mount (breadth breadth_pos relative_bound)
include ctx rk in
lemma at_speed (pic : Picture P ch Mp C₀ C a₀ t₁ m₀ r₁ tm z₀ {j₀.val})
    (iso : P.G.isolated P.L e) (el : TreeVolume.label t₁.q j₀.val = key e) (le : P.G.Q e ≤ M) :
    z₀.1 j₀.val ∈ smallVelocity (breadth bg A.b * M) := by
  let i := j₀.val
  let t := (z₀.1 i).1
  have ti : max t 0 ∈ P.P.J := ⟨le_max_right ..,_root_.max_le
    (pic.reg.clock.span i).2 P.P.origin⟩
  have f := not_not.mp (free_change rk i j₀.2).2.2
  have a : (z₀.1 i).2 = Tree.actual t₁.turn (observedTimes z₀.1) P i := by
    have m := pic.seen.eq.kept _ f
    rw [Tree.pinData,ite_eq_right (fun z => z.2 (Set.mem_singleton _))] at m
    exact m
  change ‖(z₀.1 i).2.2‖ ≤ _
  have k : Tree.physicalEdge P t₁.q i = e := by
    rw [Tree.physicalEdge,show TreeVolume.label t₁.q i = key e from el,from_key]
  rw [a,Tree.edge_speed,k]
  have h := pic.us.toPrefixOK
  have j := relative_bound (ctx.stable h) ctx.venue.matched (ctx.trace h) (ctx.light h) iso ti
  rw [norm_sub_rev] at j
  exact (norm_snd_le _).trans (j.trans (mul_le_mul_of_nonneg_left le (breadth_pos ..).le))

end
end NewtonI.Interval

