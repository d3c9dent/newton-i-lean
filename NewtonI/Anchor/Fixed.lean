import NewtonI.Anchor.Volume

open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace NewtonI.Anchor
open CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section3 SimpleGraph
open CoulombR3.Section2.Sync FirstEquality Specification
open CoulombR3.Section3.Spread (cycle_rank rank_formula rank_map rising only_grow)
open VelocityTest hiding width trajectory gain gain_one gain_pos forward backward still start start' smooth atTime root_eq child
open CoulombR3.Section3.Lag (Circuit charge_pair box content box_mem box_m ball_eq box_eq sphere bounded_box slice_box update_mp patch Branches triangular)
open NewtonI.Lag NewtonI.Spread
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 110000
set_option maxRecDepth 5000
set_option synthInstance.maxSize 8192
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] {G D : SimpleGraph V} {m k n : ℕ} {N M ζ : ℝ} {w : Sym2 V → ℝ}
open CoulombR3.Section2.Particles CoulombR3.Section3.Coordinates PinMoment CoulombR3.Section3.Coordinates.Range Reduction.Blocks
open CoulombR3.Section3.Coordinates.Replay Repeat Reduction TreeVolume Restoration

open NewtonI.Physical NewtonI.Physical.Trial NewtonI.Timing
variable {A : Cover.Family} {P Q : Trial A} {H : Full A.n} {B : Coarse.Kit}
  {bg : Physical.Background} {err C₀ C a₀ d Z D₀ ε η θ : ℝ} {h₀ : 0 < err}
  {ch : FixedChoice bg err h₀} {Mp : ℕ} {K : ℝ≥0∞}
  {r : CoulombR3.Section3.Coordinates.Range}
  {q : Branch H} {J : H.coe.Subgraph} {a : Route r H} {p₁ : Seat a}
  {tree : G.IsTree} {u v y : V} {ν : V → Measure RoughPin}
  {L : RoughSpatialField} {data : RoughFieldData B.Tbar B.T}
  {R M' W s t S : ℝ} {z z' : PhasePoint}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine
variable {u₀ v₀ : a.J.verts} {t₀ : Pins.Times A.n} {z₂ : Phases (Ed a.q) × PhasePoint}
  {time₀ : TreeVolume.Times a.q} {Y : Full A.n} {G₀ : ℝ}
variable {pair : a.J.verts × a.J.verts}

attribute [local instance high] smulPair smulPhase
variable {y₁ y₂ v₁ v₂ : V} {j₁ j₂ : I} {p : I → RoughPin} {Z₃ : V → PhasePoint}
  {ρ ρ₀ bM H₁ D₁ δ₁ τ Δ O : ℝ} {x : Pair} {fixed mode : Bool}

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

open NewtonI.Tree (priceData PriceData ceilingR roughCost capD roughLimit massLimit LawBounds)
open TreeVolume.Kick
namespace Mount

open NewtonI.Speed (law Sheet)
open CoulombR3.Section3.Anchor.Model
variable {h : Mount t₁} {test : Input h.slot → ℝ≥0∞} {j : Core t₁.q t₁.J}
  (sheet : Sheet Q ch Mp C₀ a₀ t₁)

open NewtonI.Coarse (LocalFee radius₀ tariff_bound)
open NewtonI.Tree.PriceData
open NewtonI.Rough (Large Cost)
variable {b : ℝ}

/-- All constants and logs which need to fit inside the base of the polynomial. -/
structure Pool (ch : FixedChoice bg err h₀) (a : ℝ) (n : ℕ) (b : ℝ) : Prop where
  lower : 10000000 ≤ b
  vol : unitBallVolumeR3 ≤ b
  phase : area 1 ≤ ENNReal.ofReal b
  log : Real.log n ≤ b
  two : (Real.log 2)⁻¹ ≤ b
  left : a⁻¹ ≤ b
  right : bg.T⁻¹ ≤ b
  div : ch.A₀⁻¹ ≤ b
  rad : radius₀ bg h₀ ≤ b
  time : |bg.T - -a| ≤ b
  m : |bg.M| ≤ b
  field : |bg.E| ≤ b

theorem pool (ch : FixedChoice bg err h₀) (a : ℝ) :
    ∀ᶠ n : ℕ in atTop, Pool ch a n ((n:ℝ)^kappa bg err) := by
  have k := kappa_pos bg h₀
  have t := (tendsto_rpow_atTop k).comp tendsto_natCast_atTop_atTop
  filter_upwards [t.eventually_ge_atTop 10000000,t.eventually_ge_atTop unitBallVolumeR3,
    t.eventually_ge_atTop (area 1).toReal,t.eventually_ge_atTop (Real.log 2)⁻¹,
    t.eventually_ge_atTop a⁻¹,t.eventually_ge_atTop bg.T⁻¹,t.eventually_ge_atTop ch.A₀⁻¹,
    t.eventually_ge_atTop (radius₀ bg h₀),t.eventually_ge_atTop |bg.T - -a|,
    t.eventually_ge_atTop |bg.M|,t.eventually_ge_atTop |bg.E|,
    tendsto_natCast_atTop_atTop.eventually
      ((isLittleO_log_rpow_atTop k).bound (show (0:ℝ) < 1 by norm_num))]
    with n l u p d x y z r s v f g
  have w := ENNReal.ofReal_le_ofReal p
  rw [ENNReal.ofReal_toReal (area_fin 1)] at w
  refine ⟨l,u,w,?_,d,x,y,z,r,s,v,f⟩
  simp only [Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) (kappa bg err)),
    one_mul] at g
  exact (le_abs_self _).trans g

lemma Pool.at_trial (g : Pool ch a₀ A.n ((A.n:ℝ)^kappa bg err)) (hq : P.q = qChoice bg err h₀) :
    Pool ch a₀ A.n A.b := by rw [P.scale,hq];exact g

lemma Pool.ready (g : Pool ch a₀ A.n A.b) :
    10000000 ≤ wallet bg A.b := g.lower.trans (wallet_mono bg A.b1)

include sheet in
lemma density (g : Pool ch a₀ A.n A.b) :
    Bound (wallet bg A.b) (ordinaryCost A bg ch a₀) 300 := by
  have b := wallet_mono bg A.b1
  have q := sheet.pre.choice
  have l := sheet.good.1.loc
  have m := sheet.m
  have z : LocalFee A.n (wallet bg A.b) a₀ A.T ch.A₀ := by
    rw [m.2.1]
    exact ⟨⟨l.large.sample,g.ready,(pow_le_pow_left₀ (zero_le_one.trans (A.b1.trans b))
      (wallet_paid q) 10000).trans l.large.power⟩,g.vol.trans b,g.log.trans b,g.two.trans b,
      l.left,l.right,l.charge,g.left.trans b,g.right.trans b,g.div.trans b⟩
  have u := z.large
  have r := u.unit (zero_le_one.trans sheet.sound.radius) (g.rad.trans b)
  have h := u.unit (zero_le_one.trans A.b1) b
  have d := u.unit (Real.rpow_nonneg Q.nn.le (df bg err))
    ((Real.rpow_le_rpow_of_exponent_le Q.one (df_le_kappa bg h₀)).trans
      ((show Q.N^kappa bg err = A.b by rw [Q.scale,q];rfl).le.trans b))
  have t : Physical.Prefix.profilePower A = bg.p := by
    rw [Physical.Prefix.profilePower,m.2.1,m.2.2.1];rfl
  have v := (u.fixed (a:=32) (by norm_num) (by norm_num)).mul
    (u.unit (pow_nonneg A.bp.le (2*Physical.Prefix.profilePower A))
      (show A.b^(2*Physical.Prefix.profilePower A) ≤ wallet bg A.b by
        rw [t];exact pow_le_pow_right₀ A.b1 (by unfold amount centrePow Settings.power;omega)))
  have a := (tariff_bound z sheet.sound r h d v).1
  exact ⟨a.big,(abs_of_nonneg a.nonneg).le.trans a.bound⟩
end Mount

end
end NewtonI.Anchor
