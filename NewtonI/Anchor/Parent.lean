import NewtonI.Anchor.Bundle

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
open TreeVolume.Kick (cast_sub)
variable {h : Mount t₁}
  (pic : Picture P ch Mp C₀ C a₀ t₁ m₀ r₁ tm z₀) (att : h.Attached e)
  (o : Only P (subgraph t₁) e) (sc : Stable bg P)
open CoulombR3.Section3.Anchor (Input PinsLeft Others rest merge merge_same merge_other merge_m
  area_pos area_scale rangeBox)
open NewtonI.Predict (depth)

open CoulombR3.Section3.Coordinates.Tree
def Nested (t : Pass bg h₀ H) := ∃ Q : Trial A, Agrees Q t

def Local (tm : Timer t₁) :=
  ∀ i ∈ t₁.J.verts, TimeLocal (q:=t₁.q) t₁.J tm.atRoot i

lemma local_zero (t : Pass bg h₀ H) : Local (Seed.start t) := fun _ _ => zero_local
lemma local_pin (t : Pass bg h₀ H) (i : Core t.q t.J) : Local (Seed.atEdge t i) :=
  fun _ _ => pin_local i

def table (tm : Timer t₁) (v : TreeVolume.Times t₁.q) :=
  Seed.grid t₁.q v (tm.atRoot v)

lemma table_eq (tm : Timer t₁) (v : TreeVolume.Times t₁.q) :
    table tm v = Seed.layout tm v := by
  unfold table Seed.grid Seed.layout Tree.lay gaugeAt roots blank Order.blank
  rw [(Seed.frame t₁).forest,(Seed.frame t₁).pair,(Seed.frame t₁).root]

lemma basis_at (tm : Timer t₁) (v : TreeVolume.Times t₁.q) :
    Basis (table tm v) t₁.q.order.forest t₁.q.order.R t₁.q.order.z
      (Tree.pad t₁.q v) (setRoot t₁.q.order.blank t₁.q.order.R t₁.q.order.moves
        (Tree.pad t₁.q v) (tm.atRoot v)) :=
  basis t₁.sound.ac t₁.sound.assign t₁.sound.sub t₁.sound.mt _ _

variable {v₁ : TreeVolume.Times t₁.q} (nest : Nested t₁) (loc : Local tm)

include nest in
lemma parent_internal {x y : H.verts} (mem : x ∈ t₁.J.verts)
    (par : (table tm v₁).parent x = some y) :
    s(y,x) ∈ t₁.J.edgeSet := by
  obtain ⟨_,vc⟩ := nest
  have stay := vc.1.stay
  have path := vc.1.path
  have d := (basis_at tm v₁).toDirected
  have t := d.adj par
  have l := d.ord _ _ par
  unfold ht at l
  rw [d.ass.2 _ _ t.reachable] at l
  obtain ⟨p,u,m⟩ := ((d.ass.1 x).symm.trans t.symm.reachable).exists_path_of_dist
  obtain ⟨q,v,r⟩ := (d.ass.1 x).symm.exists_path_of_dist
  rw [←m,←r] at l
  apply path _ _ (stay x x Reachable.rfl mem) mem q v
  rw [shorter d.ac t u v l,Walk.edges_concat,List.concat_eq_append]
  simp
include nest loc in
lemma same_clock {v v' : TreeVolume.Times t₁.q}
    (agree : ∀ j : Core t₁.q t₁.J, v j.val = v' j.val)
    (x : H.verts) (m : x ∈ t₁.J.verts) :
    (table tm v).anchor x = (table tm v').anchor x := by
  induction x using WellFounded.induction (measure (ht t₁.q.order.forest t₁.q.order.z)).wf with
  | h x ih =>
    have b := basis_at tm v
    have b' := basis_at tm v'
    cases y : (table tm v).parent x with
    | none =>
      exact Seed.same_times t₁.lock t₁.sound t₁.sub m (b.root_iff.mp y) (loc _ m)
        (a₁:=fun j => (v j,0)) (a':=fun j => (v' j,0)) (fun j hj => agree ⟨j,hj⟩)
    | some j =>
      have y' : (table tm v').parent x = some j := y
      have d := parent_internal nest m y
      by_cases p : t₁.q.order.R.Adj x j
      · rw [b.same p,b'.same p]
        exact ih j (b.ord _ _ y) (t₁.J.edge_vert d)
      rw [CoulombR3.Section3.Coordinates.Layout.anchor,CoulombR3.Section3.Coordinates.Layout.anchor,b.other y p,b'.other y' p]
      let e : Ed t₁.q := ⟨s(j,x),t₁.sub (b.adj y)⟩
      change max (Tree.pad t₁.q v (label t₁.q e)) 0 =
        max (Tree.pad t₁.q v' (label t₁.q e)) 0
      rw [Tree.pad_at,Tree.pad_at,agree ⟨e,d⟩]

end
end NewtonI.Anchor
