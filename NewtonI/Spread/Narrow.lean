import NewtonI.Spread.Position
import NewtonI.Speed.Grid

open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace NewtonI.Spread
open CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section3 SimpleGraph
open CoulombR3.Section2.Sync FirstEquality Specification
open CoulombR3.Section3.Spread
open VelocityTest hiding width trajectory gain gain_one gain_pos forward backward still start start' smooth atTime root_eq child
open CoulombR3.Section3.Lag (Circuit charge_pair box content box_mem box_m ball_eq box_eq sphere bounded_box slice_box update_mp patch Branches triangular)
open NewtonI.Lag
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 110000
set_option maxRecDepth 5000
set_option synthInstance.maxSize 8192
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] {G D : SimpleGraph V} {m k n : ℕ} {N M ζ x : ℝ} {w : Sym2 V → ℝ}
open CoulombR3.Section2.Particles CoulombR3.Section3.Coordinates PinMoment CoulombR3.Section3.Coordinates.Range Reduction.Blocks
open CoulombR3.Section3.Coordinates.Replay Repeat Reduction TreeVolume Restoration

open NewtonI.Physical NewtonI.Physical.Trial NewtonI.Timing
variable {A : Cover.Family} {P Q : Trial A} {H : Full A.n} {B : Coarse.Kit}
  {bg : Physical.Background} {err C₀ C a₀ d Z D₀ ε η θ : ℝ} {h₀ : 0 < err}
  {ch : FixedChoice bg err h₀} {Mp : ℕ} {K : ℝ≥0∞}
  {r : CoulombR3.Section3.Coordinates.Range}
  {q : Branch H} {J : H.coe.Subgraph} {a : Route r H} {p₁ : Seat a}
  {tree : G.IsTree} {o u v y : V} {ν : V → Measure RoughPin}
  {L : RoughSpatialField} {data : RoughFieldData B.Tbar B.T}
  {R M' W s t S : ℝ} {z z' : PhasePoint}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine CoulombR3.Section3.Coordinates.Range.g
variable {u₀ v₀ : a.J.verts} {t₀ : Pins.Times A.n} {z₂ : Phases (Ed a.q) × PhasePoint}
  {time₀ : TreeVolume.Times a.q} {Y : Full A.n} {G₀ : ℝ}
variable {pair : a.J.verts × a.J.verts}


open NewtonI.Seed NewtonI.Coordinates
open NewtonI.Speed (pins height prev)
open NewtonI.Coarse (vector errAt phaseAt)
variable {t₁ : Pass bg h₀ H} {tm : Timer t₁} {z₀ : TreeVolume.Config (Ed t₁.q)}
  {m₀ : Badge A t₁} {r₁ : Bid A t₁.q} {u₀ v₀ : t₁.J.verts}

lemma mu₁_pos : 0 < mu₁ := by norm_num [Seed.mu₁]
lemma mu₁_small : mu₁ < 1/100 := by norm_num [Seed.mu₁]

def tolerance (N M θ : ℝ) := min 1 (N^(-(1/2:ℝ)+(θ+M/2)))

lemma risk {θ : ℝ} (one : 1 ≤ N) (hm : 0 ≤ M) (th : 0 ≤ θ) :
    Risk N (tolerance N M θ) := by
  refine ⟨le_min (Real.rpow_le_one_of_one_le_of_nonpos one (by norm_num)) ?_,min_le_left ..⟩
  exact Real.rpow_le_rpow_of_exponent_le one (by linarith)

lemma risk_large {θ : ℝ} (one : 1 ≤ N) (hm : mu₁ ≤ M) (th : 0 ≤ θ) :
    N^(-(1/2:ℝ)+mu₁/2) ≤ tolerance N M θ := by
  exact le_min (Real.rpow_le_one_of_one_le_of_nonpos one (by linarith [mu₁_small]))
    (Real.rpow_le_rpow_of_exponent_le one (by linarith))

lemma risk_small {θ : ℝ} (one : 1 ≤ N) (M : ℝ) :
    tolerance N M θ ^ 2 ≤ N^(-1+M+2*θ) := by
  have pn := zero_lt_one.trans_le one
  refine le_trans (pow_le_pow_left₀ (show 0 ≤ tolerance N M θ by unfold tolerance;positivity)
    (min_le_right ..) _) ?_
  rw [←Real.rpow_mul_natCast pn.le]
  push_cast
  exact (congrArg (N^· : ℝ → ℝ) (by ring)).le
def padFee (bg : Background) (b : ℝ) := 1+b^2+bg.M+bg.E
def standby (bg : Background) (b : ℝ) := (2+climb bg (seedLimit bg))*padFee bg b
def closeFee (bg : Background) (b : ℝ) := (3*((seedLimit bg:ℝ)+1)+2)*standby bg b

lemma pad_one (bg : Background) (v : ℝ) : 1 ≤ padFee bg v := by
  unfold padFee
  linarith only [sq_nonneg v,bg.hM,bg.hE]

lemma price_one (bg : Background) (b : ℝ) : 2 ≤ standby bg b :=
  (le_add_of_nonneg_right (climb_nn ..)).trans
    (le_mul_of_one_le_right (by linarith only [climb_nn bg (seedLimit bg)]) (pad_one ..))

lemma close_nn (bg : Background) (b : ℝ) : 0 ≤ closeFee bg b := by
  have p := price_one bg b
  unfold closeFee
  exact mul_nonneg (by positivity) (by linarith only [p])

structure Narrow (P : Trial A) (bg : Background) : Prop where
  low : P.M ≤ P.N^(-(1:ℝ)/2+seedTau bg)
  k : (P.q.K:ℝ) ≤ P.N^(seedTau bg/4)
  log : Real.log P.N ≤ P.N^(seedTau bg/4)
  small : A.b^100 ≤ P.N^(seedTau bg/4)

lemma narrow_eventual (bg : Background) {err : ℝ} (h : 0 < err) :
    ∀ᶠ n : ℕ in atTop, ∀ {A : Cover.Family}, Physical.Matches bg A n →
      ∀ P : Trial A, P.q = qChoice bg err h → Narrow P bg := by
  have hp := seedTau_pos bg
  have g₁ := (time_gaps bg h).2.1
  have g₂ := (time_gaps bg h).2.2.2.1
  have j : gamma bg err < seedTau bg := by linarith
  have tp : 0 < seedTau bg/4 := by positivity
  have z : kappa bg err*100 ≤ seedTau bg/4 := by
    have l : 100 ≤ ledgerPower bg := by
      unfold ledgerPower; linarith only [Nat.cast_nonneg (α:=ℝ) bg.pTube,
        Nat.cast_nonneg (α:=ℝ) (Settings.power bg.p)]
    linarith only [mul_le_mul_of_nonneg_left l (kappa_pos bg h).le,kappa_ledger bg h,
      xi_le_eps bg h,eps_seed bg h,g₁,hp]
  filter_upwards [allowance_limit bg.T (C1choice_pos bg) j,
    ((tendsto_rpow_atTop tp).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop
      ((qChoice bg err h).K:ℝ),eventually_log_le_rpow _ tp] with n c₁ l k A m P q
  have eq : P.N = (n:ℝ) := congrArg Nat.cast m.1
  constructor
  · rw [Trial.M,q,m.2.1,eq,m.1]
    change Physical.allowance n (gamma bg err) (C1choice bg) bg.T ≤ _
    linarith only [c₁,Real.rpow_nonneg (Nat.cast_nonneg n) (-(1:ℝ)/2+seedTau bg)]
  · rw [q,eq];exact l
  · rw [eq];exact k
  rw [P.scale,q]
  change (P.N ^ kappa bg err)^100 ≤ _
  rw [←Real.rpow_mul_natCast P.nn.le]
  exact Real.rpow_le_rpow_of_exponent_le P.one (by simpa using z)

end
end NewtonI.Spread
