import NewtonI.Interval.Height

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

def close (p : LocalTestParams) (j₀ k₀ : Core t₁.q t₁.J) (v : TreeVolume.Times t₁.q) :=
  |v k₀.val - v j₀.val| ≤ 5 * window A.n p

lemma close_m (p : LocalTestParams) (j₀ k₀ : Core t₁.q t₁.J) :
    MeasurableSet {v | close p j₀ k₀ v} :=
  measurableSet_le ((measurable_pi_apply k₀.val).sub (measurable_pi_apply j₀.val)).abs
    measurable_const

def treeBid (b : Stop.Known X (qChoice bg err h₀) σ) (p : LocalTestParams) (e : Physical.Edge A.n)
    (j₀ k₀ : Core t₁.q t₁.J) (x : ℝ) : Bid A t₁.q where
  gate := {z | (X z.1).G.isolated (X z.1).L e ∧ (X z.1).G.Q e ≤ topQ p A.n x}
  value z :=
    (if close p j₀ k₀ z.2 then primaryFee bg A.n p x else 0) +
      primaryFee bg A.n p x * ENNReal.ofReal (window A.n p)
  gateB := ((Plain.iso b e).both (Known.le (b.scale e) measurable_const)).comp measurable_fst
  valueB := (Measurable.ite ((close_m p j₀ k₀).preimage measurable_snd)
    measurable_const measurable_const).add measurable_const

include ctx pay rk root sz un ne el in
lemma tree_priced (lp : Listed bg p) (x : ℝ) :
    DirectPrice X ch Mp C₀ C a₀ t₁ m₀ (treeBid b p e j₀ k₀ x) := by
  refine ⟨atEdge t₁ j₀,{j₀.val},bill j₀ k₀ p x (topQ p A.n x),?_,fit rk root,bill_m ..,?_,?_⟩
  · rintro i (rfl : i = j₀.val);exact j₀.2
  · intro P z eq pic
    have ga : (X P.P.x).G.isolated (X P.P.x).L e ∧ (X P.P.x).G.Q e ≤ topQ p A.n x := pic.gate
    rw [eq] at ga
    have h : focus t₁.J z ∈ mask (radius bg A.b) (breadth bg A.b * topQ p A.n x) j₀ :=
      ⟨root_in ctx pay pic,at_speed rk ctx pic ga.1 el ga.2⟩
    simp only [treeBid,bill,indicator_of_mem h]
    split
    next cl =>
      rw [indicator_of_mem (show focus t₁.J z ∈ joint _ _ (window A.n p) j₀ k₀ from ⟨h,cl⟩)]
    exact add_le_add bot_le le_rfl
  intro Q v win s tag
  have sheet := ctx.sheet (t₁:=t₁) (Q:=Q)
    ⟨tag.atTime,tag.back,tag_valid win.script s.toPrefixOK win.dist⟩
  exact affordable rk sheet ctx.supply sz un ne pay lp x


end
end NewtonI.Interval
