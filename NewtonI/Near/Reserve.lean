import NewtonI.Near.Saving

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

structure Tools (ch : FixedChoice bg err h₀) (a C₀ : ℝ) (B : Coarse.Kit)
    (L : RoughSpatialField) (n : ℕ) : Prop where
  fee : Speed.fixedFee ch a C₀ ≤ power n (seedTau bg)
  ready : ∀ {A : Cover.Family}, Physical.Matches bg A n →
      ∀ P : Trial A, P.q = qChoice bg err h₀ → P.Stopped → Ready bg P
  stock : Stock ch a n ((n:ℝ)^kappa bg err) L
  fine : Speed.Fine ch a n
  tight : Tight B L n

lemma tools (ch : FixedChoice bg err h₀) (a C₀ : ℝ) (ha : 0 < a) (B : Coarse.Kit)
    (L : RoughSpatialField) :
    ∀ᶠ n : ℕ in atTop, Tools ch a C₀ B L n := by
  filter_upwards [Speed.fixedFee_eventual ch a C₀,Anchor.ready bg h₀,Chord.stock ch a L,
    Speed.fine ch ha,Chord.Pivot.tight B L] with n f r s k j
  exact ⟨f,@r,s,k,j⟩

structure Context (X : Tree.Sample A.n → Trial A) (E : Set (Tree.Sample A.n))
    (ch : FixedChoice bg err h₀) (Mp : ℕ) (C₀ C a : ℝ) (B : Coarse.Kit) (L : RoughSpatialField) where
  venue : Plain.Venue X E ch Mp C₀ C a
  equip : Tools ch a C₀ B L A.n
  field : Coarse.Field A B L
  back : a = B.Tbar
  short : RoughShortField L B.Tbar B.T

namespace Context
variable (ctx : Context X E ch Mp C₀ C a₀ B L)
include ctx
lemma supply : Stock ch a₀ A.n A.b L := by rw [ctx.venue.scale]; exact ctx.equip.stock

lemma stable (w : PrefixOK P ch C₀) : Ready bg P :=
  ctx.equip.ready ctx.venue.matched P w.choice w.stop

lemma trace (w : PrefixOK P ch C₀) : P.traceSize := (w.word w ctx.venue.tuned ctx.venue.matched).tl
lemma light (w : PrefixOK P ch C₀) : P.light := Tree.observe_light ctx.venue.cal.speed w

lemma sheet (pr : Coarse.PriceReady Q ch Mp C₀ (decode t₁) t₁.q.order.moves t₁.q ∅ (tags t₁) a₀) :
    Sheet Q ch Mp C₀ a₀ t₁ := ⟨ctx.venue.cal,ctx.equip.fine,ctx.venue.matched,pr⟩
end Context

def dead (X : Tree.Sample A.n → Trial A) (t : Pass bg h₀ H) : Bid A t.q :=
  Speed.flatBid t.q (X:=X) (fun _ => False) (Known.const _) 0

lemma dead_priced (v : Plain.Venue X E ch Mp C₀ C a₀) (f : Speed.Fine ch a₀ A.n) :
    Sourced X ch Mp C₀ C a₀ t₁ m₀ (dead X t₁) := by
  apply PricedOn.sourced
  apply Speed.flat_priced (x:=0) v.cal f v.matched (Seed.start t₁) _ (fun _ => rfl)
  intro Q sheet S ne ms l
  obtain ⟨y,m⟩ := ne
  obtain ⟨P,z,_,p,_⟩ := l _ m
  exact False.elim p.gate

end
end NewtonI.Near

