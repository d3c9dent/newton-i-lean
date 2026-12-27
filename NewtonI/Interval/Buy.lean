import NewtonI.Interval.Slots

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

open NewtonI.Anchor.Mount (breadth breadth_pos relative_bound size ordinaryCost)
open TreeVolume.Kick
open CoulombR3.Section3.WindowTest (mask joint joint_m mask_m)
open CoulombR3.Section3.Anchor.Model (smallVelocity)

open NewtonI.Coarse (fixedMass)
open NewtonI.Speed (bundle card_core)
open NewtonI.Tree.PriceData
variable (sheet : Sheet Q ch Mp C₀ a₀ t₁) (gp : Stock ch a₀ A.n A.b L)
    (sz : (subgraph t₁).edgeSet.ncard ≤ seedLimit bg)
    (un : k₀.val ∉ tags t₁) (ne : j₀ ≠ k₀)

open FirstEquality (power_plus)
variable {x₁ : ℝ}

variable (pay : Funds bg h₀ C₀ A.n A.b)
open NewtonI.Speed (exponent)

variable (el : TreeVolume.label t₁.q j₀.val = key e)
    (fl : TreeVolume.label t₁.q k₀.val = key f)
    (b : Stop.Known X (qChoice bg err h₀) σ)

variable (duo : Duo P bg e f I₀ J₀) (pair₀ : Duo P bg e f I₀ (subgraph t₁))

open NewtonI.Speed (Marker)
variable {menu : Menu A bg h₀ k} {own : Owners A.n bg h₀ k (Physical.Edge A.n)}

def HasTree (b : Stop.Known X (qChoice bg err h₀) σ) (p : LocalTestParams)
    (menu : Menu A bg h₀ k) (own : Owners A.n bg h₀ k (Physical.Edge A.n)) :=
  ∀ H (t : Pass bg h₀ H), (subgraph t).edgeSet.ncard ≤ seedLimit bg →
    ∀ f : Physical.Edge A.n, key f ∈ (subgraph t).edgeSet →
    ∀ i, ∃ a, own H t a = some f ∧ menu H t a = treeRow b p t i

include ctx b in
lemma buy_tree (ht : HasTree b p menu own) (hy : y₀ ∈ E)
    (o : Hit (X y₀) bg p e s₁ s₂) (a : Duo (X y₀) bg e f I₀ J₀)
    (m : H ∈ Seed.retained (X y₀) ch J₀)
    (hr : graphNullity J₀.coe = 0) :
    Purchased b E ch Mp menu y₀ own f (cost (X y₀) p s₁ s₂ f) J₀ H := by
  have u := ctx.venue.prior _ hy
  have em : e.l ∈ J₀.verts := J₀.edge_vert (show J₀.Adj e.l e.r from a.first)
  obtain ⟨t,ap,rfl,cut,place⟩ :=
    Speed.normal_pass a.gr u ctx.venue.tuned ctx.venue.matched ⟨e.l,em⟩ m
  let t' := prune t
  have ap' : Agrees (X y₀) t' := pruned hr ap
  have rk : graphNullity (subgraph t').coe = 0 := hr
  obtain ⟨j,el⟩ := has_slot rk a.first
  obtain ⟨l,fl⟩ := has_slot rk a.next
  have z := father rk el place
  have no := cheap o a.adj fl ap' u.toPrefixOK
  have ne : j ≠ l := fun h => a.distinct (el.symm.trans (h ▸ fl : TreeVolume.label t'.q j.val = key f))
  obtain ⟨i,lo,q,hi⟩ := edgeLevel o u a.first
  let w : TreeSlot t' := ⟨⟨e,i,j,l⟩,rk,a.gr.size,el,z,no,ne⟩
  obtain ⟨a₁,who,what⟩ := ht H t' a.gr.size f a.next (index w)
  have cl : ∀ i ∈ (Seed.decode t').paths, i ∉ t'.J.edgeSet :=
    fun _ member => (prune_mem.mp member).2
  obtain ⟨d,pr⟩ := tree_ticket rk ctx el fl b lo hy o a m ap' (none_soft cut) cl q hi
    (emptyList (X y₀) Mp)
  have cp : (X y₀).CompatibleIQ (emptyList (X y₀) Mp) ((Seed.decode t').iq (X y₀)) :=
    fun _ h => False.elim (Finset.notMem_empty _ h)
  refine purchased_of_short (d:=d) b ap' who cp ?_
  rw [what,treeRow_eq]
  exact pr


end
end NewtonI.Interval
