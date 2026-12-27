import CoulombR3.Section3.SpreadInvoice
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

variable {pair : a.J.verts × a.J.verts} (vc : a.Compatible B U A ε D₀ Z b₀ k hn hc)

variable (s₀ : Sample n (minR r B) (sizeR r B) B.T B.Tbar A) (bd : TreeVolume.Bounded r B A n)
    {τ u₁ J₂ F Y₁ : ℝ} {cost : ℝ≥0∞}

variable (bounds : Layout.Scaled n (sizeR r B) (freight r B A n) F Y₁ u₁ J₂)
    (gate : Layout.Gates B L C (Layout.coverSize (sizeR r B) J₂) (sizeR r B))

def charges (r : Coordinates.Range) (B : ExtendedBackground) (L : RoughSpatialField)
    (C R A F : ℝ) (l n : ℕ) :=
  Layout.tally B L C R n (freight r B A n) (sizeR r B) (2*F) l

include s₀ in
lemma fits_price (c : clear a) (j : Core a.q a.J) :
    Fits n (sizeR r B) B.T B.Tbar (freight r B A n)
      (TreeVolume.tariff r B U A a.q a.mode a.F p₁.use j.val) := by
  unfold TreeVolume.tariff
  split
  · have z := radius_small s₀.one r H a.mode
    exact s₀.lost z.1 (z.2.trans (Real.rpow_le_one_of_one_le_of_nonpos s₀.one (by norm_num)))
  rw [ite_eq_right (fun h => c j h.1)]
  exact s₀.basic

include s₀ bounds in
theorem afford {price : ℝ≥0∞}
    (gate : Layout.Gates B data.field C (Layout.coverSize (sizeR r B) J₂) (sizeR r B))
    (hr : 0 ≤ R) (sm : Fintype.card a.J.verts ≤ l) (c : clear a)
    (aff : price * (charges r B data.field C R A F l n * ENNReal.ofReal (Y₁*u₁^2)) ≤ a.target θ) :
    (invoice a B data.field A C R F Y₁ u₁ price).Costs B U A θ := by
  let p₁ := Seat.zero a
  let ρ (j : Core a.q a.J) := TreeVolume.tariff r B U A a.q a.mode a.F p₁.use j.val
  change (∫⁻ y, price * value p₁ B data.field A C R F Y₁ u₁ y
    ∂((Measure.pi (pinLaw ρ)).prod volume)) ≤ _
  rw [lintegral_const_mul _ value_m]
  refine (mul_le_mul' le_rfl ?_).trans aff
  exact Layout.group_estimate (h:=actualLayout p₁) (ρ:=ρ) (U:=u₁) data s₀
    (by linarith [gate.high]) hr sm gate.size bounds.high bounds.loss
    (by linarith [bounds.count] : 1 ≤ 2*F) (fun j => tariff_meas _ _ _ _ _ _ _ _ _)
    (fun j => tariff_fin _ _ _ _ _ _ _ _ _) (fits_price s₀ c)

end
end CoulombR3.Section3.Spread
