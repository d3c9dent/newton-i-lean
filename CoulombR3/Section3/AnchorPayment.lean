import CoulombR3.Section3.AnchorRates
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff Interval
namespace CoulombR3.Section3.Anchor
open Section1 Section2 SimpleGraph Section2.Sync FirstEquality Specification VelocityTest Spread
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 420000
set_option synthInstance.maxHeartbeats 80000
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] {G D : SimpleGraph V} {m k n : ℕ} {N M ζ x : ℝ} {w : Sym2 V → ℝ}

open Section2.Particles Diagonal Orbit Coordinates PinMoment Coordinates.Range Reduction.Blocks
open Coordinates.Replay Repeat Reduction TreeVolume Restoration TreeVolume.Kick
variable {P : GroupSystem n} {H : Full n} {B : ExtendedBackground}
  {A b₀ bM d Z D₀ ε η θ C : ℝ} {r : Coordinates.Range} {U : Pins.Calibration}
  {i j b l M₀ : ℕ} {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {K : ℝ≥0∞}
  {q : Branch H} {J : H.coe.Subgraph} {a : Route r H} {p₁ : Seat a}
  {tree : G.IsTree} {o : V} {ν : V → Measure RoughPin}
  {L : RoughSpatialField} {data : RoughFieldData B.Tbar B.T}
  {R M' W s t S : ℝ} {z z' : PhasePoint}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine Coordinates.Range.g

variable {u₀ v₀ : a.J.verts} {t₀ : Pins.Times n} {z₂ : Phases (Ed a.q) × PhasePoint}
  {time₀ : TreeVolume.Times a.q} {Y : Full n} {G₀ : ℝ}


variable {a₀ ρ ρ₀ t₁ t₂ c₀ : ℝ} {f : R3 → R3}

variable {I₀ D₀' : Full n} {e f : LocalEdge P} {G₁ : PulseProfile P e.left e.right}
    {x : Pair} {mode : Bool} {j₀ j₁ : Core a.q a.J}
variable (num : Numbers r θ η) (vc : a.Compatible B U A ε D₀ Z b₀ k hn hc)
    (g : Grown r B A b₀ η k (labels hn hc) I₀ (a.J.map H.hom))
    (panel : Panel r B U bM ε d Z D₀ A C k b n data)
    (l₀ : p₁.Lives B U bM d Z A k b hn hc t₀)
    (rel : p₁.RelationAt P (project a.q t₀) z₂)

namespace Mount
variable (h : Mount a) (att : h.Attached e)
    (u : Only B A hn hc (a.J.map H.hom) e)

variable {y : Input h.slot} {test : Input h.slot → ℝ≥0∞} {mt : Measurable test}

variable (pn : 1 ≤ (n:ℝ)) (bm : 0 ≤ bM) (low : (n:ℝ)^(-(1/3:ℝ)) ≤ M)

include pn low in
lemma price_slow :
    power n (4/3+8*r.p.nu) * power n (-2+6*r.p.nu) * power n (18*r.p.nu) ^ 2 ≤
      power n (60*r.p.nu) * ENNReal.ofReal M ^ 2 := by
  have p := zero_lt_one.trans_le pn
  refine le_trans ?_ (mul_le_mul_right (pow_le_pow_left' (ENNReal.ofReal_le_ofReal low) 2) _)
  change _ ≤ power n _ * power n (-(1/3:ℝ))^2
  rw [← power_times,← power_times,←power_plus p,←power_plus p,←power_plus p]
  apply power_le pn
  push_cast;linarith [r.p.hnu_pos]

def invoice (r : Coordinates.Range) (B : ExtendedBackground) (U : Pins.Calibration)
    (bM A : ℝ) (l n : ℕ) (mode : Bool) (M : ℝ) (K : ℝ≥0∞) :=
  toll r B U bM A l n * (power n (loss r mode) * ENNReal.ofReal M ^ 2) * K

include pn bm low
set_option maxHeartbeats 1500000 in
lemma slow_payment :
    let T := primary n
    let R := Frame.budget r B U bM l true n
    ENNReal.ofReal (slowHeight n r.p.nu) * ENNReal.ofReal (B.T - -B.Tbar) *
     ((area T * area T)⁻¹ * (area (size r B) * area (widthSlow r B U n) *
      (area R * area (2*R)*K))) ≤ invoice r B U bM A l n true M K := by
  have p : 0 < primary n := Rp _ (zero_lt_one.trans_le pn)
  have j := area_pos p
  have q := area_fin (primary n)
  have a := Frame.budget_pos r B U bm l true pn
  dsimp only
  rw [area_scale (show (0:ℝ) ≤ 2 by norm_num) a.le,width_area pn,slow_area pn bm]
  have u : (area (primary n) * area (primary n)) ≠ 0 := mul_ne_zero j.ne' j.ne'
  have v : (area (primary n) * area (primary n)) ≠ ⊤ := by finiteness
  unfold invoice
  calc
    _ = (area (primary n)*area (primary n))⁻¹ * (area (primary n)*area (primary n) *
        (slowRate r B U bM l * (power n (4/3+8*r.p.nu)*power n (-2+6*r.p.nu) *
          power n (18*r.p.nu)^2) * K)) := by
      change power n (4/3+8*r.p.nu) * _ * _ = _
      unfold slowRate
      rw [pow_two (unit ..),pow_two (power ..)]
      ac_rfl
    _ ≤ _ := by
      rw [ENNReal.inv_mul_cancel_left u v]
      exact mul_le_mul' (mul_le_mul' le_self_add (price_slow pn low)) le_rfl

lemma fast_payment :
    let T := primary n
    let R := Frame.budget r B U bM l false n
    ENNReal.ofReal (TreeVolume.constant r B A * Real.log n ^ 3) *
      ENNReal.ofReal (B.T - -B.Tbar) * ENNReal.ofReal (257*unitBallVolumeR3*(width r B U*M)^2) *
        ((area T)⁻¹ * (area (size r B) * (area R*K))) ≤
        invoice r B U bM A l n false M K := by
  have p : 0 < primary n := Rp _ (zero_lt_one.trans_le pn)
  dsimp only
  rw [fast_area pn bm,mul_pow,←mul_assoc (257*unitBallVolumeR3),
    ENNReal.ofReal_mul (show 0 ≤ 257*unitBallVolumeR3 * width r B U^2 by positivity [unitBallVolumeR3_nonneg])]
  have e : ENNReal.ofReal (M^2) ≤ ENNReal.ofReal M ^ 2 := by
    exact le_of_eq (ENNReal.ofReal_pow ((Real.rpow_pos_of_pos (zero_lt_one.trans_le pn) _).le.trans low) _)
  unfold invoice
  rw [loss,ite_eq_right (by decide),power_zero,one_mul]
  calc
    _ = (area (primary n))⁻¹ * (area (primary n)*(fastRate r B U bM A l n *
      ENNReal.ofReal (M^2) * K)) := by unfold fastRate;ac_rfl
    _ ≤ _ := by
      rw [ENNReal.inv_mul_cancel_left (area_pos p).ne' (area_fin _)]
      exact mul_le_mul' (mul_le_mul' le_add_self e) le_rfl
end Mount

end
end CoulombR3.Section3.Anchor
