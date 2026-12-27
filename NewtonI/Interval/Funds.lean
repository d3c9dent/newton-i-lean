import NewtonI.Interval.TreeVolume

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

structure Funds (bg : Background) {err : ℝ} (h₀ : 0 < err) (C₀ : ℝ) (n : ℕ) (b : ℝ) : Prop where
  pos : 1 ≤ (n:ℝ)
  log : Real.log n ≤ b
  rx : scopeX bg h₀ ≤ b
  rv : scopeV bg h₀ C₀ ≤ b
  part : (n:ℝ)^(dg bg err/2) ≤ b

lemma funds (bg : Background) (h₀ : 0 < err) (C₀ : ℝ) :
    ∀ᶠ n : ℕ in atTop, Funds bg h₀ C₀ n ((n:ℝ)^kappa bg err) := by
  have k := kappa_pos bg h₀
  have w := (tendsto_rpow_atTop k).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 1,eventually_log_le_rpow _ k,
    w.eventually_ge_atTop (scopeX bg h₀),w.eventually_ge_atTop (scopeV bg h₀ C₀)]
    with n h l rx rv
  have h' : 1 ≤ (n:ℝ) := by exact_mod_cast h
  exact ⟨h',l,rx,rv,Real.rpow_le_rpow_of_exponent_le h'
    (by linarith only [k,dg_df bg h₀,df_le_kappa bg h₀])⟩

variable (pay : Funds bg h₀ C₀ A.n A.b)
include pay gp sheet in
lemma cash : overhead A ch a₀ ≤ power A.n (seedTau bg/100) := by
  have l := wallet_mono bg A.b1
  have lb := gp.large
  have b := Bound.fixed lb ((abs_of_pos A.bp).le.trans l)
  have a := (Bound.fixed lb (gp.time.trans l)).pay
  rw [←sheet.m.2.1] at a
  have t := Bound.fixed lb (u₁:=10) (by norm_num;linarith only [gp.ready])
  have w := Bound.fixed lb (u₁:=257) (by norm_num;linarith only [gp.ready])
  have r := Bound.fixed lb ((abs_of_nonneg unitBallVolumeR3_nonneg).le.trans (gp.vol.trans l))
  have c := (Mount.density sheet gp.toPool).pay
  have k : Charge (wallet bg A.b) (bundle ch a₀) (seedLimit bg+1) := by
    simpa only [one_mul,Speed.bundle] using ((Bound.fixed lb (gp.mass.trans l)).pay.pow (seedLimit bg+1))
  have h : 0 ≤ Coarse.radius₀ bg h₀ := zero_le_one.trans sheet.sound.radius
  have u : Bound (wallet bg A.b) (ceilingR (priceData A bg ch a₀)) 3 :=
    (Bound.fixed lb ((abs_of_nonneg h).le.trans (gp.rad.trans l))).add (b.pow 2)
  have d : Bound (wallet bg A.b) (breadth bg A.b) 3 := (Bound.base lb).pow 3
  have m := Mount.area_bound (W:=radius bg A.b) gp.toPool (breadth_pos bg A).le d
  have xs := (c.mul a).mul ((w.mul r).mul (d.pow 2)).pay
  have xt := (c.mul t.pay).mul ((w.mul r).mul (u.pow 2)).pay
  have one : Charge (wallet bg A.b) 1 309 := by
    refine ⟨lb,one_le_pow₀ (ENNReal.one_le_ofReal.mpr (one_le_two.trans lb))⟩
  have j := (Bound.fixed lb ((abs_of_nonneg (Real.log_nonneg Q.one)).le.trans (pay.log.trans l))).pay
  exact Mount.paid ((((m.mul xs).mul k).mul (Mount.plus_charge xt one)).mul j) sheet.pre.choice
    (by push_cast;linarith only [Nat.cast_nonneg (α:=ℝ) (seedLimit bg)])

include ctx pay in
lemma root_in (pic : Picture P ch Mp C₀ C a₀ t₁ m₀ r₁ tm z₀ {j₀.val}) :
    z₀.2 ∈ Metric.closedBall 0 (radius bg A.b) := by
  obtain ⟨h,v⟩ := pic.root ctx.venue.cal ctx.venue.matched
  rw [Metric.mem_closedBall,dist_zero_right] at h v ⊢
  have l := wallet_mono bg A.b1
  have g := one_le_two.trans ctx.supply.large
  refine max_le (h.trans ((pay.rx.trans l).trans (le_self_pow₀ g (by decide : 3 ≠ 0)))) ?_
  exact v.trans ((mul_le_mul (pay.rv.trans l) (pay.part.trans l) (Real.rpow_nonneg P.nn.le _)
    (zero_le_one.trans g)).trans ((sq _).symm.le.trans (pow_le_pow_right₀ g (by decide : 2 ≤ 3))))


end
end NewtonI.Interval
