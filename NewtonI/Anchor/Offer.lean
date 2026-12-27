import NewtonI.Anchor.Polynomial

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

lemma paid {i : ℕ} {u : ℝ≥0∞} (x : Charge (wallet bg A.b) u i)
    (q : P.q = qChoice bg err h₀)
    (j : (i:ℝ)*100 ≤ 1000000*((seedLimit bg:ℝ)+1)) :
    u ≤ power A.n (seedTau bg/100) := by
  refine x.le.trans ?_
  have l := scaled_price bg h₀
  have m := mul_le_mul_of_nonneg_left j (mul_nonneg (kappa_pos bg h₀).le
    (Nat.cast_nonneg (amount bg)))
  rw [←ENNReal.ofReal_pow (zero_le_two.trans x.large),wallet,P.scale,q]
  change ENNReal.ofReal (((P.N ^ kappa bg err)^amount bg)^i) ≤ _
  rw [←Real.rpow_mul_natCast P.nn.le,←Real.rpow_mul_natCast P.nn.le]
  exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_le P.one
    (show kappa bg err * amount bg * (i:ℝ) ≤ seedTau bg/100 by linarith only [m,l]))

lemma loss_le (bg : Physical.Background) (mode : Bool) : loss bg mode ≤ 60*nu bg := by
  unfold loss;split;exact le_rfl;exact mul_nonneg (by norm_num) (nu_pos bg).le

def allowance (bg : Physical.Background) (n : ℕ) (mode : Bool) (M : ℝ) (K : ℝ≥0∞) :=
  power n (seedTau bg/100) * (power n (loss bg mode) * ENNReal.ofReal M ^ 2) * K

include sheet
theorem amount_paid (gp : Pool ch a₀ A.n A.b) (fixed : Bool) (mode : Bool) :
    invoice bg A.b (A.T - -a₀) (size A fixed) (ordinaryCost A bg ch a₀) A.n mode M K ≤
      allowance bg A.n mode M K := by
  have a := toll_bound sheet gp fixed
  have b := paid a sheet.pre.choice (by push_cast;linarith only [Nat.cast_nonneg (α:=ℝ) (seedLimit bg)])
  exact mul_le_mul' (mul_le_mul' b le_rfl) le_rfl

theorem afford [Short B] (low : (A.n:ℝ)^(-(1/3:ℝ)) ≤ M)
    (gp : Pool ch a₀ A.n A.b) (firm : ¬lost t₁.q h.slot.val)
    (pay : h.costed Q ch a₀ K test) (mt : Measurable test)
    {fee : ℝ≥0∞} {S : Set (Inside t₁)} :
    localCost Q ch a₀ t₁ (S.indicator (fun y => fee * h.bill tm B fixed L M test mt y)) ≤
      fee * allowance bg A.n h.mark M K := by
  refine le_trans (lintegral_mono (Set.indicator_le_self _ _)) ?_
  change (∫⁻ y, fee * h.bill tm B fixed L M test mt y ∂_) ≤ _
  rw [lintegral_const_mul _ (bill_m _)]
  exact mul_le_mul_right ((l_anchorvolume sheet low firm pay mt).trans (amount_paid sheet gp fixed h.mark)) _
end Mount

end
end NewtonI.Anchor
