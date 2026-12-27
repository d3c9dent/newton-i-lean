import NewtonI.Interval.Price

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

include lp in
lemma room (x : ℝ) (t : Pass bg h₀ H) :
    exponentDue bg p x alpha0 + seedTau bg/100 + (x-1+4*p.chi) + 60*nu bg ≤
      Seed.target t := by
  have c : (insideCost t.q t.J:ℝ) ≤ 2 * (Gcut bg:ℝ) := by
    exact_mod_cast (show insideCost t.q t.J ≤ 2 * Gcut bg from VelocityTest.inside_le t)
  have r := mul_le_mul_of_nonneg_right (rate_band bg t.cut).2
    (Nat.cast_nonneg (α:=ℝ) (insideCost t.q t.J))
  have l := mul_le_mul_of_nonneg_left c (lam_pos bg).le
  have d := Anchor.nu_gap bg
  have b := Spread.lam_budget bg
  have m := Spread.lam_room bg
  unfold Seed.target exponentDue extraLoss LocalTestParams.chi
  norm_num [mu₁,lamStar,alpha0,beta0,gamma0] at d b m ⊢
  linarith only [r,l,lp.range.2.1,d,b,m,Speed.neg_le bg,Speed.tau_nu bg,nu_pos bg,lam_pos bg]

include sheet in
lemma speed_fiber (sz : (subgraph t₁).edgeSet.ncard ≤ seedLimit bg)
    (ms : MeasurableSet S₁) (firm : ¬TreeVolume.lost t₁.q j₀.val)
    (low : (A.n:ℝ)^(-(1/3:ℝ)) ≤ M)
    (inside : ∀ z ∈ S₁, z.2 ∈ Metric.closedBall 0 (radius bg A.b))
    (actual : j₀.val ∉ tags t₁ → ∀ z ∈ S₁, z.1 j₀ ∈ smallVelocity (breadth bg A.b * M)) :
    localLaw Q ch a₀ t₁ S₁ ≤ quickOver A ch a₀ * ENNReal.ofReal (M^2) *
      power A.n (15*nu bg) := by
  have mp := (Real.rpow_pos_of_pos (show 0 < (A.n:ℝ) from Q.nn) _).trans_le low
  have fi := sheet.fin
  let K := (speedPrice A ch a₀ + 1) * ENNReal.ofReal (M^2) * power A.n (15*nu bg)
  refine le_trans (b:=area (radius bg A.b) * (K * bundle ch a₀))
    (phase_cost ms (fun {z} h => inside z h) ?_) (by unfold quickOver K;exact le_of_eq (by ring))
  intro z
  apply sheet.point sz ms z j₀
  intro g
  by_cases u : j₀.val ∈ tags t₁
  · refine (measure_mono (subset_univ _)).trans ((sheet.slow u).trans ?_)
    rw [power_plus (n:=A.n) Q.nn]
    refine mul_le_mul_left (le_trans ?_ (le_mul_of_one_le_left' (le_add_left le_rfl))) _
    refine ENNReal.ofReal_le_ofReal (le_trans ?_ (pow_le_pow_left₀ (Real.rpow_nonneg (show 0 ≤ (A.n:ℝ) from Q.nn.le) _) low 2))
    rw [←Real.rpow_mul_natCast (show 0 ≤ (A.n:ℝ) from Q.nn.le)];norm_num
  have u' : ¬tagged t₁.F t₁.q j₀.val := fun h => u ⟨firm,h,notMem_empty _⟩
  have v : Speed.law Q ch a₀ t₁ j₀ (smallVelocity (breadth bg A.b * M)) ≤
      speedPrice A ch a₀ * ENNReal.ofReal (M^2) := by
    unfold speedPrice
    rw [mul_assoc _ (ENNReal.ofReal (257*_*_)),← ENNReal.ofReal_mul' (sq_nonneg M),
      mul_assoc (257*unitBallVolumeR3),←mul_pow]
    exact Mount.velocity_cost (Mount.ordinary sheet u' firm) (zero_lt_one.trans_le
      (ceilingR_one sheet.sound)) (mul_pos (breadth_pos ..) mp)
  have o : 1 ≤ power A.n (15*nu bg) := ENNReal.one_le_ofReal.mpr
    (Real.one_le_rpow Q.one (mul_nonneg (by norm_num) (nu_pos bg).le))
  refine (measure_mono ?_).trans (v.trans ((mul_le_mul_left (le_add_right le_rfl) _).trans
    (le_mul_of_one_le_right' o)))
  intro i hi
  simpa only [update_self] using actual u (update g j₀ i,z) hi


end
end NewtonI.Interval

