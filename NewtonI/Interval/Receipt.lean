import NewtonI.Interval.Variable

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

open CoulombR3.Section3.WindowTest (renew moved movable moved_bound)
variable {T₀ : Set (Pins.Times A.n)} {K₀ K₁ K₂ : ℝ≥0∞}
    {F₀ : TreeVolume.Times q → ℝ≥0∞}

variable (high : P.N^(x₁ - seedTau bg) ≤ P.G.w e)
    (floor₁ : 3/10 ≤ x₁) (lp : Listed bg p)
    (st : PrefixOK P ch C₀)
    (low : P.G.w f ≤ P.N^P.L.lamStar)
    (clean : ∀ j ∈ (Seed.decode t₁).paths, j ∉ t₁.J.edgeSet)
    (mem : H ∈ Seed.retained P ch (subgraph t₁))
    (play : Playback P bg (Seed.decode t₁) t₁.q.order.moves)
    (agree : t₁.F = marks P bg H)
    (recs : Records P bg (Seed.decode t₁) (book t₁ m₀))
    {F₁ : TreeVolume.Times t₁.q → ℝ≥0∞}
    (dom : ∀ v, Window P ch Mp t₁ m₀ v →
      (if close p j₀ k₀ v then primaryFee bg A.n p x₁ else 0) +
        primaryFee bg A.n p x₁ * ENNReal.ofReal (window A.n p) ≤ F₁ v)

include ctx hit rk pair₀ high el fl st clean mem play agree recs dom in
lemma tree_integral (pr : P.Prescribed Mp) :
    (∫⁻ v, part P t₁ (shortTimes P bg ch.B (Seed.decode t₁) pr)
      (cost P p s₁ s₂ f) v ∂Seed.law P t₁.q) ≤ ∫⁻ v, F₁ v ∂Seed.law P t₁.q := by
  have l : P.G.w f ≤ P.N^P.L.lamStar := by rw [L_spec st];exact hit.low f pair₀.adj
  rcases le_or_gt (P.G.star f) (P.N^(-P.L.a/2)) with small|large
  · exact variable_times hit rk ctx el fl pair₀ high st l clean mem play agree recs dom small pr
  exact fixed_times hit rk el fl pair₀ high st l mem play agree recs dom large pr

include ctx b rk el fl floor₁ in
lemma tree_ticket (hy : y₀ ∈ E)
    (o : Hit (X y₀) bg p e s₁ s₂) (a : Duo (X y₀) bg e f I₀ (subgraph t₁))
    (m : H ∈ Seed.retained (X y₀) ch (subgraph t₁)) (ap : Agrees (X y₀) t₁)
    (sf : Soft (X y₀) t₁) (cl : ∀ j ∈ (Seed.decode t₁).paths, j ∉ t₁.J.edgeSet)
    (q : (X y₀).G.Q e ≤ topQ p A.n x₁)
    (hi : (X y₀).N^(x₁-seedTau bg) ≤ (X y₀).G.w e)
    (pr : (X y₀).Prescribed Mp) :
    ∃ d : Badge A t₁,
      loadCost (X y₀) bg err (subgraph t₁) H
        (shortTimes (X y₀) bg ch.B (Seed.decode t₁) pr) (cost (X y₀) p s₁ s₂ f) ≤
          ticket X E ch Mp t₁ d (protect b t₁ (treeBid b p e j₀ k₀ x₁)) y₀ := by
  have u := (ctx.venue.prior _ hy).toPrefixOK
  have pl := ap.play u sf
  obtain ⟨d,w⟩ := book_exists pl u ap.2.2
  refine ⟨d,(ap.fixed u (short_meas ..) _).trans (mul_le_mul_right ?_ _)⟩
  let r := protect b t₁ (treeBid b p e j₀ k₀ x₁)
  let F := fun v => (region X E ch Mp t₁ d r).indicator r.value (y₀,v)
  refine tree_integral (F₁:=F) o rk ctx el fl a hi u cl m pl ap.2.2 w ?_ pr
  intro v hv
  have h : (y₀,v) ∈ region X E ch Mp t₁ d r := ⟨hy,hv,⟨guard_of a.gr ap,o.iso,q⟩⟩
  exact le_of_eq ((indicator_of_mem h r.value).trans (available b floor₁ o.listed u.stop v j₀ k₀ e)).symm


end
end NewtonI.Interval
