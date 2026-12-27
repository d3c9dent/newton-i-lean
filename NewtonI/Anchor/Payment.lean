import NewtonI.Anchor.Rates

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
variable {b d₁ : ℝ} (pn : 1 ≤ (n:ℝ)) (bw : 1 ≤ b)
variable (bg : Physical.Background) (low : (n:ℝ)^(-(1/3:ℝ)) ≤ M)
include pn low in
lemma price_slow :
    power n (4/3+8*nu bg) * power n (-2+6*nu bg) * power n (18*nu bg) ^ 2 ≤
      power n (60*nu bg) * ENNReal.ofReal M ^ 2 := by
  have p := zero_lt_one.trans_le pn
  refine le_trans ?_ (mul_le_mul_right (pow_le_pow_left' (ENNReal.ofReal_le_ofReal low) 2) _)
  change _ ≤ power n _ * power n (-(1/3:ℝ))^2
  rw [← power_times,← power_times,←power_plus p,←power_plus p,←power_plus p]
  apply power_le pn
  push_cast;linarith [nu_pos bg]

include pn bw low
set_option maxHeartbeats 1500000 in
lemma slow_payment :
    let T := primary n
    let R := price bg b n true
    ENNReal.ofReal (slowHeight n (nu bg)) * ENNReal.ofReal (d) *
     ((area T * area T)⁻¹ * (area (W) * area (widthSlow bg b n) *
      (area R * area (2*R)*K))) ≤ invoice bg b d W D₁ n true M K := by
  have p : 0 < primary n := Real.rpow_pos_of_pos (zero_lt_one.trans_le pn) _
  have j := area_pos p
  have q := area_fin (primary n)
  have a : 0 < price bg b n true := by
    unfold price factor extra bonus primary
    have e := zero_lt_one.trans_le (bw.trans (wallet_mono bg bw))
    have k := zero_lt_one.trans_le pn
    simp only [ite_eq_left rfl]
    positivity
  dsimp only
  rw [area_scale (show (0:ℝ) ≤ 2 by norm_num) a.le,width_area pn bw bg,slow_area pn bw bg]
  have u : (area (primary n) * area (primary n)) ≠ 0 := mul_ne_zero j.ne' j.ne'
  have v : (area (primary n) * area (primary n)) ≠ ⊤ := by finiteness
  unfold invoice
  calc
    _ = (area (primary n)*area (primary n))⁻¹ * (area (primary n)*area (primary n) *
        (slowRate bg b d W * (power n (4/3+8*nu bg)*power n (-2+6*nu bg) *
          power n (18*nu bg)^2) * K)) := by
      change power n (4/3+8*nu bg) * _ * _ = _
      unfold slowRate
      rw [pow_two (unit ..),pow_two (power ..)]
      ac_rfl
    _ ≤ _ := by
      rw [ENNReal.inv_mul_cancel_left u v]
      exact mul_le_mul' (mul_le_mul' le_self_add (price_slow pn bg low)) le_rfl

lemma fast_payment :
    let T := primary n
    let R := price bg b n false
    ENNReal.ofReal (D₁) *
      ENNReal.ofReal (d) * ENNReal.ofReal (257*unitBallVolumeR3*(breadth bg b*M)^2) *
        ((area T)⁻¹ * (area (W) * (area R*K))) ≤
        invoice bg b d W D₁ n false M K := by
  have p : 0 < primary n := Real.rpow_pos_of_pos (zero_lt_one.trans_le pn) _
  dsimp only
  rw [fast_area pn bw bg,mul_pow,←mul_assoc (257*unitBallVolumeR3),
    ENNReal.ofReal_mul (show 0 ≤ 257*unitBallVolumeR3 * breadth bg b^2 by positivity [unitBallVolumeR3_nonneg])]
  have e : ENNReal.ofReal (M^2) ≤ ENNReal.ofReal M ^ 2 := by
    exact le_of_eq (ENNReal.ofReal_pow ((Real.rpow_pos_of_pos (zero_lt_one.trans_le pn) _).le.trans low) _)
  unfold invoice
  rw [loss,ite_eq_right (by decide),power_zero,one_mul]
  calc
    _ = (area (primary n))⁻¹ * (area (primary n)*(fastRate bg b d W D₁ *
      ENNReal.ofReal (M^2) * K)) := by unfold fastRate;ac_rfl
    _ ≤ _ := by
      rw [ENNReal.inv_mul_cancel_left (area_pos p).ne' (area_fin _)]
      exact mul_le_mul' (mul_le_mul' le_add_self e) le_rfl
end Mount

end
end NewtonI.Anchor

