import NewtonI.Interval.Far
import CoulombR3.Section3.WindowReprice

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

/-- Strip internal edges from the possible synchronisation paths.
In nullity zero the replay only invokes exterior cycles. -/
def prune (t : Pass bg h₀ H) : Pass bg h₀ H :=
  { t with S := t.S \ t.J.edgeSet, main := fun _ m => t.main m.1 }

lemma prune_mem {j : Sym2 H.verts} : j ∈ (decode (prune t₁)).paths ↔
    j ∈ (decode t₁).paths ∧ j ∉ t₁.J.edgeSet := by
  unfold Seed.decode
  dsimp only
  rw [Set.mem_toFinset,Set.mem_toFinset]
  rfl

lemma pruned_valid (a : Agrees P t₁) : (decode (prune t₁)).Valid bg P := by
  obtain ⟨i,b,c,d,g,n,m,r,y,x,z,v,h⟩ := a.1.valid
  have l : (decode (prune t₁)).paths ⊆ (decode t₁).paths := fun _ u => (prune_mem.mp u).1
  exact ⟨i,b,c,d,g,n,m,r,y,x,(Finset.card_le_card l).trans z,fun _ u => v (l u),h⟩

include rk in
lemma pruned_manual {l : List (Move H.verts)} {j : ℕ} {Z : Finset (Sym2 H.verts)}
    (a : Agrees P t₁)
    (m : Manual t₁.q.order.blank t₁.q.order.R (pinRates P bg (decode t₁)) Z i l j)
    (u : ∀ x ∈ l, x ∈ t₁.q.order.moves) :
    Manual t₁.q.order.blank t₁.q.order.R (pinRates P bg (decode (prune t₁))) Z i l j := by
  induction m with
  | nil i => exact .nil i
  | @cons i j x l y d _ ih =>
    refine .cons ⟨?_,y.common⟩ d (ih fun b h => u b (.tail _ h))
    intro d' L' k v
    have w := y.apply L' k v
    cases x with
    | weak e => exact w
    | ordinary e r => exact w
    | group E =>
      intro e m
      obtain ⟨F,t,b,s⟩ := w e m
      have spine : CoulombR3.Section3.Coordinates.spine t₁.q.order.forest F e := by
        intro f hf ne
        rw [(Seed.frame t₁).forest]
        exact a.1.valid.2.2.2.2.2.2.2.2.2.2.2.1 (s (Finset.mem_erase.mpr ⟨ne,hf⟩))
      refine ⟨F,t,b,fun f hf => prune_mem.mpr ⟨s hf,fun h => ?_⟩⟩
      obtain ⟨ne,g⟩ := Finset.mem_erase.mp hf
      have sub : embedEdge H f ∈ (subgraph t₁).edgeSet := by
        rw [subgraph,Subgraph.edgeSet_map]
        exact ⟨_,h,rfl⟩
      exact never_cross rk sub ⟨E,u _ (.head _),e,m,F,t.loop,t.mem,spine,f,g,ne,rfl⟩

include rk in
lemma pruned (a : Agrees P t₁) : Agrees P (prune t₁) := by
  have b := a.1
  refine ⟨⟨pruned_valid a,Seed.frame _,b.list,b.eq,b.mid,b.missing,b.short,?_,b.locked,
    b.sizes,b.stay,b.center,b.path,b.long,b.ask,b.inside⟩,a.2⟩
  exact ⟨pruned_manual rk a a.1.written.outer (fun _ h => List.mem_append_left _ h),
    pruned_manual rk a a.1.written.inner (fun _ h => List.mem_append_right _ h)⟩

end
end NewtonI.Interval



