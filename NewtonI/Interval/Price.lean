import NewtonI.Interval.Cyclic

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

include el in
lemma forest_main (pic : Picture P ch Mp C₀ C a₀ t₁ m₀ r₁ tm z₀)
    (w : P.N^(3/10:ℝ) ≤ P.G.w e) : ¬TreeVolume.lost t₁.q j₀.val := by
  intro no
  have z := Tree.lost_price (Seed.scheme t₁) pic.reg.script t₁.turn no
  rw [Tree.physicalEdge,el,Trial.label,edge_key] at z
  exact (Real.rpow_lt_rpow_of_exponent_lt P.G.N_one
    ((rate_lt t₁).trans (by norm_num [mu₁] : mu₁ < 3/10))).not_ge (w.trans z)

include ctx in
lemma ordinary_speed (pic : Picture P ch Mp C₀ C a₀ t₁ m₀ r₁ tm z₀)
    (firm : ¬TreeVolume.lost t₁.q j₀.val) (clear : j₀.val ∉ tags t₁)
    (iso : P.G.isolated P.L e) (el : TreeVolume.label t₁.q j₀.val = key e) (le : P.G.Q e ≤ M) :
    z₀.1 j₀.val ∈ smallVelocity (breadth bg A.b * M) := by
  let i := j₀.val
  let t := (z₀.1 i).1
  have ti : max t 0 ∈ P.P.J := ⟨le_max_right ..,_root_.max_le
    (pic.reg.clock.span i).2 P.P.origin⟩
  have f := not_not.mp firm
  have a : (z₀.1 i).2 = Tree.actual t₁.turn (observedTimes z₀.1) P i := by
    have m := pic.seen.eq.kept _ f
    rw [Tree.pinData,ite_eq_right (fun z => clear (pair_tagged pic.reg.script pic.us.toPrefixOK pic.reg.dist z.1))] at m
    exact m
  change ‖(z₀.1 i).2.2‖ ≤ _
  have k : Tree.physicalEdge P t₁.q i = e := by
    rw [Tree.physicalEdge,show TreeVolume.label t₁.q i = key e from el,from_key]
  rw [a,Tree.edge_speed,k]
  have h := pic.us.toPrefixOK
  have j := relative_bound (ctx.stable h) ctx.venue.matched (ctx.trace h) (ctx.light h) iso ti
  rw [norm_sub_rev] at j
  exact (norm_snd_le _).trans (j.trans (mul_le_mul_of_nonneg_left le (breadth_pos ..).le))

include ctx pay in
lemma free_root (pic : Picture P ch Mp C₀ C a₀ t₁ m₀ r₁ tm z₀) :
    z₀.2 ∈ Metric.closedBall 0 (radius bg A.b) := by
  obtain ⟨h,v⟩ := pic.root ctx.venue.cal ctx.venue.matched
  rw [Metric.mem_closedBall,dist_zero_right] at h v ⊢
  have l := wallet_mono bg A.b1
  have g := one_le_two.trans ctx.supply.large
  refine max_le (h.trans ((pay.rx.trans l).trans (le_self_pow₀ g (by decide : 3 ≠ 0)))) ?_
  exact v.trans ((mul_le_mul (pay.rv.trans l) (pay.part.trans l) (Real.rpow_nonneg P.nn.le _)
    (zero_le_one.trans g)).trans ((sq _).symm.le.trans (pow_le_pow_right₀ g (by decide : 2 ≤ 3))))

def quickOver (A : Cover.Family) (ch : FixedChoice bg err h₀) (a : ℝ) :=
  area (radius bg A.b) * ((speedPrice A ch a + 1) * bundle ch a)

include sheet gp in
lemma quickOver_le : quickOver A ch a₀ ≤ power A.n (seedTau bg/100) := by
  have l := wallet_mono bg A.b1
  have lb := gp.large
  have a := (Bound.fixed lb (gp.time.trans l)).pay
  rw [←sheet.m.2.1] at a
  have w := Bound.fixed lb (u₁:=257) (by norm_num;linarith only [gp.ready])
  have r := Bound.fixed lb ((abs_of_nonneg unitBallVolumeR3_nonneg).le.trans (gp.vol.trans l))
  have c := (Mount.density sheet gp.toPool).pay
  have k : Charge (wallet bg A.b) (bundle ch a₀) (seedLimit bg+1) := by
    simpa only [one_mul,Speed.bundle] using ((Bound.fixed lb (gp.mass.trans l)).pay.pow (seedLimit bg+1))
  have d : Bound (wallet bg A.b) (breadth bg A.b) 3 := (Bound.base lb).pow 3
  have m := Mount.area_bound (W:=radius bg A.b) gp.toPool (breadth_pos bg A).le d
  have xs := (c.mul a).mul ((w.mul r).mul (d.pow 2)).pay
  have one : Charge (wallet bg A.b) 1 309 := by
    refine ⟨lb,one_le_pow₀ (ENNReal.one_le_ofReal.mpr (one_le_two.trans lb))⟩
  exact Mount.paid (m.mul ((Mount.plus_charge xs one).mul k)) sheet.pre.choice
    (by push_cast;linarith only [Nat.cast_nonneg (α:=ℝ) (seedLimit bg)])


end
end NewtonI.Interval
