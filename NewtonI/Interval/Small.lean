import NewtonI.Interval.Quick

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

variable (vc : Agrees P t₁) (ap : PrefixOK P ch C₀)
    (high : P.N^(x₁ - seedTau bg) ≤ P.G.w e)
    (floor₁ : 3/10 ≤ x₁) (lp : Listed bg p)

variable {S₁ : Set (Inside t₁)}
open NewtonI.Speed (localLaw)

abbrev FastKey (bg : Background) := Fin (Speed.bins bg) × Marker bg
def quickRow (b : Stop.Known X (qChoice bg err h₀) σ) (p : LocalTestParams)
    (t : Pass bg h₀ H) (u : FastKey bg) : Bid A t.q :=
  if sz : (subgraph t).edgeSet.ncard ≤ seedLimit bg then
    if h : ∃ j : Core t.q t.J, number sz j = u.2 then
      quickBid b p h.choose (Speed.exponent bg u.1)
    else Near.dead X t
  else Near.dead X t

include sz in
lemma quickRow_eq (p : LocalTestParams) (j : Core t₁.q t₁.J) (i : Fin (Speed.bins bg)) :
    quickRow b p t₁ (i,number sz j) = quickBid b p j (Speed.exponent bg i) := by
  have u : ∃ j' : Core t₁.q t₁.J, number sz j' = number sz j := ⟨j,rfl⟩
  rw [quickRow,dite_eq_left sz]
  dsimp only
  rw [dite_eq_left u,number_inj sz u.choose_spec]

include ctx pay lp in
lemma quickRow_ok (t : Pass bg h₀ H) (u : FastKey bg) (d : Badge A t) :
    Budgeted X ch Mp C₀ C a₀ t d (quickRow b p t u) := by
  unfold quickRow
  split_ifs
  · exact .inl (quick_ok ctx pay b lp _ _)
  all_goals exact .inl (Near.dead_priced ctx.venue ctx.equip.fine)

def HasQuick (b : Stop.Known X (qChoice bg err h₀) σ) (p : LocalTestParams)
    (menu : Menu A bg h₀ k) (own : Owners A.n bg h₀ k (Physical.Edge A.n)) :=
  ∀ H (t : Pass bg h₀ H), (subgraph t).edgeSet.ncard ≤ seedLimit bg →
    ∀ f : Physical.Edge A.n, key f ∈ (subgraph t).edgeSet →
    ∀ i, ∃ a, own H t a = some f ∧ menu H t a = quickRow b p t i

include ctx pay b in
lemma buy_quick (ht : HasQuick b p menu own) (hy : y₀ ∈ E)
    (o : Hit (X y₀) bg p e s₁ s₂) (a : Duo (X y₀) bg e f I₀ (subgraph t₁))
    (m : H ∈ Seed.retained (X y₀) ch (subgraph t₁)) (ap : Agrees (X y₀) t₁)
    (sf : Soft (X y₀) t₁) (qu : Quick (X y₀) t₁ f) :
    Purchased b E ch Mp menu y₀ own f (cost (X y₀) p s₁ s₂ f) (subgraph t₁) H := by
  have u := ctx.venue.prior _ hy
  obtain ⟨j,el⟩ := from_kept (present_main o a ap u.toPrefixOK)
  obtain ⟨i,lo,q,hi⟩ := edgeLevel o u a.first
  obtain ⟨r,who,what⟩ := ht H t₁ a.gr.size f a.next (i,number a.gr.size j)
  rw [quickRow_eq a.gr.size b] at what
  refine purchased_of_request b u hy a.gr m
    ⟨t₁,emptyList (X y₀) Mp,r,ap,rfl,sf,fun _ h => False.elim (Finset.notMem_empty _ h),who,?_⟩
  rw [what]
  intro v _
  refine ⟨⟨e,el,o.big.le,o.iso,q⟩,(part_le ..).trans ?_⟩
  exact (charge_for t₁ p (D_bound _ _ _)).trans
    (swap_bound pay u.toPrefixOK p (quick_charge o a ap u.toPrefixOK hi lo qu))


end
end NewtonI.Interval

