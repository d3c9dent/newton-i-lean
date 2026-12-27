import CoulombR3.Section3.AnchorMajor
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

variable (pn : 1 ≤ (n:ℝ)) (bm : 0 ≤ bM)
def unit (B : ExtendedBackground) (U : Pins.Calibration) (bM : ℝ) (l : ℕ) :=
  ENNReal.ofReal (Frame.cost B U bM l)^6
def loss (r : Coordinates.Range) (mode : Bool) := if mode then 60*r.p.nu else 0

def slowRate (r : Coordinates.Range) (B : ExtendedBackground) (U : Pins.Calibration)
    (bM : ℝ) (l : ℕ) :=
  ENNReal.ofReal (B.T - -B.Tbar) * area (size r B) * area (width r B U + 2) *
    ENNReal.ofReal 2 ^ 6 * (unit B U bM l)^2

def fastRate (r : Coordinates.Range) (B : ExtendedBackground) (U : Pins.Calibration)
    (bM A : ℝ) (l n : ℕ) :=
  ENNReal.ofReal (TreeVolume.constant r B A * Real.log n ^ 3) *
    ENNReal.ofReal (B.T - -B.Tbar) * ENNReal.ofReal (257 * unitBallVolumeR3 * (width r B U)^2) *
    area (size r B) * unit B U bM l

def toll (r : Coordinates.Range) (B : ExtendedBackground) (U : Pins.Calibration)
    (bM A : ℝ) (l n : ℕ) := slowRate r B U bM l + fastRate r B U bM A l n

lemma rate_mild (r : Coordinates.Range) (B : ExtendedBackground) (U : Pins.Calibration)
    (bM A : ℝ) (l : ℕ) : Mild (toll r B U bM A l) := by
  have c : Mild fun n => ENNReal.ofReal (TreeVolume.constant r B A * Real.log n ^ 3) := by
    refine ((Mild.real (TreeVolume.constant r B A)).mul (Mild.log.pow 3)).mono ?_
    filter_upwards [eventually_ge_atTop 1] with n h
    have p : 1 ≤ (n:ℝ) := by exact_mod_cast h
    have f : 1 ≤ TreeVolume.constant r B A := le_max_left ..
    exact le_of_eq (by rw [ENNReal.ofReal_mul (zero_le_one.trans f),
      ENNReal.ofReal_pow (Real.log_nonneg p)])
  have f : unit B U bM l ≠ ⊤ := by unfold unit; finiteness
  have m : slowRate r B U bM l ≠ ⊤ := by
    unfold slowRate
    have := area_fin (size r B)
    have := area_fin (width r B U+2)
    finiteness
  exact (Mild.const m).add ((((c.mul (Mild.real _)).mul (Mild.real _)).mul
    (Mild.const (area_fin _))).mul (Mild.const f))

include pn bm
lemma fast_area : area (Frame.budget r B U bM l false n) =
    unit B U bM l * area (primary n) := by
  rw [Frame.budget,weightExtra,ite_eq_right (by decide),mul_one,
    area_scale (zero_le_one.trans (Frame.cost_one _ _ bm l))
      (show 0 ≤ primary n from (Rp _ (zero_lt_one.trans_le pn)).le)]
  rfl

lemma slow_area : area (Frame.budget r B U bM l true n) =
    unit B U bM l * power n (18*r.p.nu) * area (primary n) := by
  have p := zero_lt_one.trans_le pn
  have f := zero_le_one.trans (Frame.cost_one B U bm l)
  rw [Frame.budget,weightExtra,ite_eq_left rfl,area_scale
    (mul_nonneg f (zero_le_one.trans (penalty_one r pn))) (show 0 ≤ primary n from (Rp _ p).le),
    ENNReal.ofReal_mul f,mul_pow]
  change _ * power n (3*r.p.nu) ^ 6 * _ = _
  rw [←power_times,show 3*r.p.nu*(↑(6:ℕ):ℝ) = 18*r.p.nu by push_cast;ring]
  rfl

omit bm in
lemma width_area : area (widthSlow r B U n) =
    power n (-2+6*r.p.nu)*area (width r B U+2) := by
  have p := zero_lt_one.trans_le pn
  rw [widthSlow,mul_comm,area_scale (show 0 ≤ slowScale n r.p.nu by unfold slowScale; positivity)
    (by linarith [width_pos r B U])]
  change power n (-(1/3:ℝ)+r.p.nu)^6 * _ = _
  rw [←power_times,show (-(1/3:ℝ)+r.p.nu)*(↑(6:ℕ):ℝ) = -2+6*r.p.nu by push_cast;ring]
end Mount

end
end CoulombR3.Section3.Anchor
