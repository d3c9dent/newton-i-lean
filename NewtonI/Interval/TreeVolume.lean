import NewtonI.Interval.Laws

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

def radius (bg : Background) (b : ℝ) := wallet bg b ^ 3
def window (n : ℕ) (p : LocalTestParams) := (n:ℝ)^(-p.nu)

def primaryFee (bg : Background) (n : ℕ) (p : LocalTestParams) (x : ℝ) :=
  power n (10*p.chi + seedTau bg - x) * ENNReal.ofReal (Real.log n)

def bill (j₀ k₀ : Core t₁.q t₁.J) (p : LocalTestParams) (x M : ℝ) (z : Inside t₁) :=
  let Y := breadth bg A.b * M
  let W := radius bg A.b
  let R := window A.n p
  let K := primaryFee bg A.n p x
  (joint W Y R j₀ k₀).indicator (fun _ => K) z +
    (mask W Y j₀).indicator (fun _ => K * ENNReal.ofReal R) z

lemma bill_m (j₀ k₀ : Core t₁.q t₁.J) (p : LocalTestParams) (x M : ℝ) :
    Measurable (bill j₀ k₀ p x M) :=
  (measurable_const.indicator (joint_m ..)).add (measurable_const.indicator (mask_m ..))

def timeToll (A : Cover.Family) (ch : FixedChoice bg err h₀) (a : ℝ) :=
  timePrice (ceilingR (priceData A bg ch a)) (ordinaryCost A bg ch a)

def overhead (A : Cover.Family) (ch : FixedChoice bg err h₀) (a : ℝ) :=
  area (radius bg A.b) * speedPrice A ch a * bundle ch a * (timeToll A ch a + 1) *
    ENNReal.ofReal (Real.log A.n)

include rk sheet sz un ne in
lemma bill_cost (mp : 0 < M) (p : LocalTestParams) (x : ℝ) :
    localCost Q ch a₀ t₁ (bill j₀ k₀ p x M) {j₀.val} ≤ overhead A ch a₀ *
      power A.n (10*p.chi+seedTau bg-x) * power A.n (-p.nu) * ENNReal.ofReal (M^2) := by
  let ν' := directLaw Q ch a₀ j₀
  letI : ∀ i, IsFiniteMeasure (ν' i) := direct_fin sheet j₀
  have cap : 1 ≤ fixedMass ch a₀ := le_max_left ..
  have v := speedCost rk sheet mp j₀
  have t := ordinary (j:=k₀) rk sheet j₀ (fun m => un (tagsFor_sub t₁ _ m))
  have ct : ∀ E : Set RoughPin, ∀ s : ℝ, (∀ q ∈ E, |q.1-s| ≤ 5*window A.n p) →
      ν' k₀ E ≤ timeToll A ch a₀ * ENNReal.ofReal (window A.n p) :=
    fun E s => time_cost t (zero_lt_one.trans_le (ceilingR_one sheet.sound)) E s
  have m := mask_cost (ν:=ν') cap (card_core sz) (direct_mass sheet j₀) v (radius bg A.b)
  have u := joint_cost (ν:=ν') cap (card_core sz) (direct_mass sheet j₀) v ct (radius bg A.b) ne
  change (∫⁻ z, bill j₀ k₀ p x M z ∂((Measure.pi ν').prod volume)) ≤ _
  unfold bill
  dsimp only
  rw [lintegral_add_left (measurable_const.indicator (joint_m ..)),
    lintegral_indicator (joint_m ..),lintegral_indicator (mask_m ..),setLIntegral_const,setLIntegral_const]
  refine (add_le_add (mul_le_mul_right u _) (mul_le_mul_right m _)).trans_eq ?_
  unfold overhead Speed.bundle primaryFee window FirstEquality.power
  ring


end
end NewtonI.Interval
