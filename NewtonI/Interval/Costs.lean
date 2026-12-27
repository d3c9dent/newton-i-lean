import NewtonI.Interval.Resale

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

variable (high : P.N^(x₁ - seedTau bg) ≤ P.G.w e)
    (floor₁ : 3/10 ≤ x₁) (lp : Listed bg p)

lemma mass_key (P : Trial A) (f : Physical.Edge A.n) :
    P.eventμ (key f) univ = ENNReal.ofReal (P.G.w f) := by
  rw [← Near.price_key,←P.event_mass,measureReal_def,ENNReal.ofReal_toReal (P.event_finite _).measure_univ_lt_top.ne]

include rk pair₀ high in
lemma sold (p : LocalTestParams) :
    swapRate P t₁ p * P.eventμ (key f) univ ≤ primaryFee bg A.n p x₁ := by
  have b : coreInv P t₁ * P.G.w f ≤ P.N^(seedTau bg-x₁) := by
    refine (tree_price rk pair₀).trans ?_
    rw [show seedTau bg-x₁ = -(x₁-seedTau bg) by ring,Real.rpow_neg P.nn.le]
    simpa only [one_div] using one_div_le_one_div_of_le (Real.rpow_pos_of_pos P.nn _) high
  have a : ENNReal.ofReal (coreInv P t₁) * ENNReal.ofReal (P.G.w f) ≤
      power A.n (seedTau bg-x₁) := by
    rw [←ENNReal.ofReal_mul (core_pos ..).le]
    exact ENNReal.ofReal_le_ofReal b
  rw [fee_eq,mass_key,mul_right_comm,mul_right_comm _ (power A.n (10*p.chi)),primaryFee]
  refine mul_le_mul_left ?_ _
  rw [add_sub_assoc,add_comm, power_plus (n:=A.n) P.nn]
  exact mul_le_mul_left a _

include floor₁ lp in
lemma fee_low (s : P.Stopped) :
    primaryFee bg A.n p x₁ + primaryFee bg A.n p x₁ * ENNReal.ofReal (window A.n p) ≤
      power A.n (Seed.ceiling bg) := by
  have w : ENNReal.ofReal (window A.n p) ≤ 1 := ENNReal.ofReal_le_one.mpr
    (Real.rpow_le_one_of_one_le_of_nonpos P.one (neg_nonpos.mpr p.hnu_pos.le))
  let g := 10*p.chi+seedTau bg-x₁
  let z := primaryFee bg A.n p x₁
  have c : z+z ≤ 1 := by
    have a := P.sizes s
    have t : (2:ℝ≥0∞) ≤ power A.n P.L.nu := by
      have v : (2:ℝ) ≤ P.N^P.L.nu := le_trans (by norm_num) a.four
      exact (show (2:ℝ≥0∞) = ENNReal.ofReal 2 by norm_num).le.trans (ENNReal.ofReal_le_ofReal v)
    have h : z ≤ power A.n g * power A.n P.L.nu :=
      mul_le_mul_right (ENNReal.ofReal_le_ofReal a.log) _
    rw [←mul_two]
    refine (mul_le_mul' h t).trans ?_
    rw [←power_plus (n:=A.n) P.nn,←power_plus (n:=A.n) P.nn,←FirstEquality.power_zero (n:=A.n)]
    apply FirstEquality.power_le P.one
    unfold g seedTau LocalTestParams.chi
    linarith only [floor₁,(tiny p).1,(tiny P.L).1,lp.range.1]
  refine (add_le_add le_rfl (mul_le_of_le_one_right' w)).trans (c.trans ?_)
  rw [←FirstEquality.power_zero (n:=A.n)]
  exact FirstEquality.power_le P.one (by unfold Seed.ceiling;positivity)

include b lp floor₁ in
lemma available (s : (X y₀).Stopped) (v : TreeVolume.Times t₁.q)
    (j₀ k₀ : Core t₁.q t₁.J) (e : Physical.Edge A.n) :
    (protect b t₁ (treeBid b p e j₀ k₀ x₁)).value (y₀,v) =
      (treeBid b p e j₀ k₀ x₁).value (y₀,v) := by
  apply min_eq_left
  refine le_trans ?_ (fee_low floor₁ lp s)
  simp only [treeBid]; split
  · exact le_rfl
  exact add_le_add bot_le le_rfl


end
end NewtonI.Interval

