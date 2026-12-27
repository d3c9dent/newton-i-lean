import NewtonI.Anchor.Pins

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
open TreeVolume.Kick (cast_sub)
variable {h : Mount t₁}
  (pic : Picture P ch Mp C₀ C a₀ t₁ m₀ r₁ tm z₀) (att : h.Attached e)
  (o : Only P (subgraph t₁) e) (sc : Stable bg P)
open NewtonI.Speed (amp amp_one)

def factor (bg : Physical.Background) (b N : ℝ) (mode : Bool) := wallet bg b ^ 20 * extra bg N mode
def price (bg : Physical.Background) (b N : ℝ) (mode : Bool) := factor bg b N mode * primary N

structure Ready (bg : Physical.Background) (P : Trial A)  : Prop extends Stable bg P where
  tree : (16*amp bg)^(seedLimit bg+1) ≤ wallet bg A.b

lemma ready (bg : Physical.Background) (h : 0 < err) :
    ∀ᶠ n : ℕ in atTop, ∀ {A : Cover.Family}, Matches bg A n →
      ∀ P : Trial A, P.q = qChoice bg err h → P.Stopped → Ready bg P := by
  have t := (tendsto_rpow_atTop (kappa_pos bg h)).comp tendsto_natCast_atTop_atTop
  filter_upwards [stable bg h,t.eventually_ge_atTop ((16*amp bg)^(seedLimit bg+1))]
    with n g v A m P q s
  have e : (n:ℝ)^kappa bg err = A.b := by rw [P.scale,q,m.1];rfl
  exact ⟨g m P q s,(v.trans e.le).trans (wallet_mono _ A.b1)⟩

namespace Stable
include sc
lemma wallet_one : 1 ≤ wallet bg A.b := by linarith only [sc.large]
lemma extra_ge (mode : Bool) : 1 ≤ extra bg P.N mode := by
  unfold extra;split;exact sc.bonus_one;exact le_rfl
lemma factor_ge (mode : Bool) : 1 ≤ factor bg A.b P.N mode :=
  one_le_mul_of_one_le_of_one_le (one_le_pow₀ sc.wallet_one) (sc.extra_ge _)
lemma price_pos (mode : Bool) : 0 < price bg A.b P.N mode :=
  mul_pos (zero_lt_one.trans_le (sc.factor_ge _)) (Real.rpow_pos_of_pos P.nn _)
lemma price_lt (mode : Bool) : price bg A.b P.N mode < secondary P.N := by
  have v : extra bg P.N mode ≤ bonus bg P.N := by
    unfold extra;split;exact le_rfl;exact sc.bonus_one
  refine lt_of_lt_of_le ?_ sc.bill.2
  exact mul_lt_mul_of_pos_right (lt_of_lt_of_le (mul_lt_mul_of_pos_right
    (pow_lt_pow_right₀ (by linarith only [sc.large] : 1 < wallet bg A.b) (by decide : 20 < 21))
    (zero_lt_one.trans_le (sc.extra_ge _))) (mul_le_mul_of_nonneg_left v (pow_nonneg (zero_le_one.trans sc.wallet_one) _)))
    (show 0 < primary P.N from Real.rpow_pos_of_pos P.nn _)
lemma price_one (mode : Bool) : price bg A.b P.N mode ≤ 1 :=
  (sc.price_lt mode).le.trans (Real.rpow_le_one_of_one_le_of_nonpos P.one
    (by linarith only [mu_gap.2.1,mu_gap.2.2]))
lemma due_ge (mode : Bool) : primary P.N ≤ due bg A.b P.N mode :=
  le_mul_of_one_le_left (primary_nn P)
    (one_le_mul_of_one_le_of_one_le (one_le_pow₀ sc.wallet_one) (sc.extra_ge _))
end Stable

lemma Ready.affordable (g : Ready bg P) (k : ℕ) (le : k ≤ seedLimit bg+1) (mode : Bool) :
    Frame.cascade bg k (2*due bg A.b P.N mode) (primary P.N) (reserve P.N) ≤
      price bg A.b P.N mode := by
  have a := g.toStable
  have u := a.due_ge mode
  have t := a.primary_room
  have d := (primary_nn P).trans u
  have b : (16*amp bg)^k ≤ wallet bg A.b :=
    (pow_le_pow_right₀ (by linarith only [amp_one bg]) le).trans g.tree
  refine le_trans (mul_le_mul_of_nonneg_left
    (show 2*due bg A.b P.N mode + primary P.N + reserve P.N ≤ 4 * due bg A.b P.N mode by
      linarith only [u,t]) (pow_nonneg (by linarith only [amp_one bg]) _)) ?_
  rw [←mul_assoc]
  refine le_trans (mul_le_mul_of_nonneg_right (mul_le_mul b
    (by linarith only [a.large] : 4 ≤ wallet bg A.b) (by norm_num)
    (zero_le_one.trans a.wallet_one)) d) ?_
  unfold price factor due
  exact le_of_eq (by ring)


end
end NewtonI.Anchor

