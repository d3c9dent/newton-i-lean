import NewtonI.Interval.Swap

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

include pair₀ in
lemma edge_ready (_m : H ∈ Seed.retained P ch (subgraph t₁))
    {u : Pins.Times A.n} (old : u ∈ shortTimes P bg ch.B (Seed.decode t₁) pr) :
    u (key e) ∉ edgeException P e (d2 bg) ∧ u (key f) ∉ edgeException P f (d2 bg) := by
  have l : subgraph t₁ ≤ H := mapped_le t₁.J
  have a := (old.1 _ (Subgraph.edgeSet_mono l pair₀.first)).2
  have z := (old.1 _ (Subgraph.edgeSet_mono l pair₀.next)).2
  simp only [pairException,from_key] at a z
  exact ⟨a,z⟩

include hit rk pair₀ high el fl st low mem play agree recs dom in
lemma fixed_times (large : P.N^(-P.L.a/2) < P.G.star f) (pr : P.Prescribed Mp) :
    (∫⁻ v, part P t₁ (shortTimes P bg ch.B (Seed.decode t₁) pr)
      (cost P p s₁ s₂ f) v ∂Seed.law P t₁.q) ≤ ∫⁻ v, F₁ v ∂Seed.law P t₁.q := by
  apply lintegral_mono
  intro v
  by_cases z : part P t₁ (shortTimes P bg ch.B (Seed.decode t₁) pr)
      (cost P p s₁ s₂ f) v = 0
  · exact z.le.trans bot_le
  obtain ⟨u,old,rfl⟩ := part_live z
  have a := dom _ (project_in st.stop mem play agree recs (short_subset old))
  have w := sold rk pair₀ high p
  rw [mass_key] at w
  refine (part_le ..).trans (le_trans ?_ a)
  split
  · exact ((charge_for t₁ p (D_bound P f _)).trans w).trans (le_add_right le_rfl)
  next far =>
    have k := edge_ready pair₀ mem old
    have h : ¬ |u (key f) - u (key e)| ≤ 5 * P.G.H p := by
      simp only [close,TreeVolume.project,Function.comp_apply,fl,el] at far
      exact far
    have t := away hit st.stop large low (centred hit k.1) h k.2
    have z := (D_meas (P:=P) (f:=f) measurableSet_Icc).trans
      (mul_le_mul_of_nonneg_left t (Real.log_nonneg P.one))
    refine (charge_for t₁ p z).trans ?_
    rw [zero_add,mul_comm (P.G.H p),ENNReal.ofReal_mul (P.G.ww _).le,←mul_assoc]
    exact mul_le_mul_left w _


end
end NewtonI.Interval

