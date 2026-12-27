import CoulombR3.Section3.SpreadReserve
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace CoulombR3.Section3.Spread
open Section1 Section2 SimpleGraph Section2.Sync FirstEquality Specification VelocityTest
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] {G D : SimpleGraph V} {m k n : ℕ} {N M ζ x : ℝ} {w : Sym2 V → ℝ}

open Section2.Particles Diagonal Orbit Coordinates PinMoment Coordinates.Range Reduction.Blocks
open Coordinates.Replay Repeat Reduction TreeVolume Restoration TreeVolume.Kick
variable {P : GroupSystem n} {H : Full n} {B : ExtendedBackground}
  {A b₀ bM d Z D₀ ε η θ C : ℝ} {r : Coordinates.Range} {U : Pins.Calibration}
  {i j b l M₀ : ℕ} {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {K : ℝ≥0∞}
  {q : Branch H} {J : H.coe.Subgraph} {a : Route r H} {p₁ : Seat a}
  {tree : G.IsTree} {o u v y : V} {ν : V → Measure RoughPin}
  {L : RoughSpatialField} {data : RoughFieldData B.Tbar B.T}
  {R M' W s t S : ℝ} {z z' : PhasePoint}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine Coordinates.Range.g

variable {u₀ v₀ : a.J.verts} {t₀ : Pins.Times n} {z₂ : Phases (Ed a.q) × PhasePoint}
  {time₀ : TreeVolume.Times a.q} {Y : Full n} {G₀ : ℝ}

variable {a₁ b₁ x₁ F : ℝ}

variable (num : Numbers r θ η) (pn : 1 ≤ (n:ℝ)) (hm : 0 ≤ M)
    (branch : insideCost a.q a.J = 0 ∨ mu₁ ≤ M)
    (ul : a₁ ≤ r.α) (al : 0 ≤ a₁)

def budget (r : Coordinates.Range) (B : ExtendedBackground) (l : ℕ) :=
  2 + 2*(8*amp B)^l*(1+2*bulkK0 r.β+scaleMax r B+2)
def reach (r : Coordinates.Range) (B : ExtendedBackground) (l : ℕ) :=
  budget r B l + sizeR r B
def precision (r : Coordinates.Range) (B : ExtendedBackground) (l : ℕ) :=
  (3*l+2)*budget r B l
def testSize (r : Coordinates.Range) (B : ExtendedBackground) (L : RoughSpatialField) (l : ℕ) :=
  let e := Layout.coverSize (sizeR r B) (precision r B l)
  max 6 (max e (max (widen B L e) (2*tall (sizeR r B))))

lemma size_one (r : Coordinates.Range) (B : ExtendedBackground) : 1 ≤ sizeR r B :=
  (boundsR _ _).1
lemma budget_low (r : Coordinates.Range) (B : ExtendedBackground) (l : ℕ) :
    2 ≤ budget r B l := by
  have := amp_pos B
  have := zero_lt_one.trans_le (size_one r B)
  have := B.hL0
  unfold budget scaleMax
  exact le_add_of_nonneg_right (by positivity)
lemma precision_nn (r : Coordinates.Range) (B : ExtendedBackground) (l : ℕ) :
    0 ≤ precision r B l := by
  have := budget_low r B l
  exact mul_nonneg (by positivity) (by linarith)
lemma gate (r : Coordinates.Range) (B : ExtendedBackground) (L : RoughSpatialField) (l : ℕ) :
    Layout.Gates B L (testSize r B L l) (Layout.coverSize (sizeR r B) (precision r B l))
      (sizeR r B) := by
  unfold testSize
  dsimp
  refine ⟨le_max_left ..,(le_max_left ..).trans (le_max_right ..),
    (le_max_left ..).trans ((le_max_right ..).trans (le_max_right ..)),
    (le_max_right ..).trans ((le_max_right ..).trans (le_max_right ..)),?_⟩
  unfold Layout.coverSize
  linarith [precision_nn r B l,size_one r B]

include num pn branch
lemma err_m (B : ExtendedBackground) (l : ℕ) :
    totalError B l (traceCap r B M n) (shift a) ≤ budget r B l * tolerance n M θ := by
  have u := add_le_add (cap_m num pn B M)
    (shift_m num pn branch rfl.le r.ha.le)
  rw [←add_mul] at u
  have := amp_pos B
  unfold totalError budget
  rw [add_mul 2 _ (tolerance ..),mul_assoc _ (_+2)]
  exact (mul_le_mul_of_nonneg_left u (by positivity)).trans (le_add_of_nonneg_left
    (by unfold tolerance;positivity))

end
end CoulombR3.Section3.Spread
