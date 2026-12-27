import CoulombR3.Section3.ChordPowers
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff Interval
namespace CoulombR3.Section3.OneChord
open Section1 Section2 SimpleGraph Section2.Sync FirstEquality Specification VelocityTest Spread Anchor
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 420000
set_option synthInstance.maxHeartbeats 80000
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] {G D : SimpleGraph V} {k n : ℕ} {N M ζ x : ℝ} {w : Sym2 V → ℝ}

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


variable {a₀ ρ ρ₀ t₁ t₂ c₀ : ℝ}

variable {T a₁ F₁ d₁ d₂ p₁' m₁ τ₁ δ u₁ α₁ : ℝ}
  {i₀ i₁ : Fin n} {x y u v w : V} {j₁ j₂ : I} {p p' : I → RoughPin}
  {X : ℝ → Pair} {z₁ z₂' : R3} {mode : Bool}
  {ν₁ : I → Measure RoughPin} {ξ : I}

namespace Pivot
variable (h : Frame D I)

variable {j : RoughPin} {π : PinsLeft h.slot} {o : Input h.slot}

variable {Y : Pair} {μ : Others h.slot → Measure RoughPin} {E F : Set (Input h.slot)}
  {K₁ K₂ : ℝ≥0∞} {i₁ i₂ : Others h.slot}

def fieldZone (r : Coordinates.Range) (B : ExtendedBackground) (U : Pins.Calibration)
    (L : RoughSpatialField) (n : ℕ) (mode : Bool) (W : ℝ) (v x y : V) :=
  watch h r B U L n mode W (gap n) (gap n ^ 2) (3*broad n) v x y ∪
    watch h r B U L n mode W (gap n) (delay n) (3*thin n) v x y

def zone (r : Coordinates.Range) (B : ExtendedBackground) (U : Pins.Calibration)
    (L : RoughSpatialField) (n : ℕ) (mode : Bool) (W : ℝ) :=
  remove h (gap n) (floorV n) ∪ ⋃ v, ⋃ x, ⋃ y, fieldZone h r B U L n mode W v x y

def estimate (r : Coordinates.Range) (B : ExtendedBackground) (A W : ℝ) (l n : ℕ) :=
  (l:ℝ≥0∞) * (speedFee r B A n l + ((l+2:ℕ):ℝ≥0∞)*windowsFee r B A n l) +
    l * (l * (l * (slide r B A W n l * 3 + slide r B A W n l * 3)))

lemma estimate_mild (r : Coordinates.Range) (B : ExtendedBackground) (A W : ℝ) (l : ℕ) :
    Mild (estimate r B A W l) := by
  have c : Mild fun n => ENNReal.ofReal (fee r B A n) := by
    refine ((Mild.real (TreeVolume.constant r B A)).mul (Mild.log.pow 3)).mono ?_
    filter_upwards [eventually_ge_atTop 1] with n h
    have p : 1 ≤ (n:ℝ) := by exact_mod_cast h
    have f : 1 ≤ TreeVolume.constant r B A := le_max_left ..
    exact le_of_eq (by rw [TreeVolume.fee,ENNReal.ofReal_mul (zero_le_one.trans f),
      ENNReal.ofReal_pow (Real.log_nonneg p)])
  have b := Mild.const (show bulk r B A l ≠ ⊤ by unfold bulk;finiteness)
  have a := Mild.const (show (l:ℝ≥0∞) ≠ ⊤ by finiteness)
  have q := Mild.const (show ((l+2:ℕ):ℝ≥0∞) ≠ ⊤ by finiteness)
  have j := Mild.const (show (3:ℝ≥0∞) ≠ ⊤ by finiteness)
  have f (x y : ℝ) := ((c.mul (Mild.real x)).mul (Mild.real y)).mul b
  have g : Mild (fun n => slide r B A W n l * 3) := (f _ _).mul j
  exact (a.mul ((f _ _).add (q.mul (f _ _)))).add (a.mul (a.mul (a.mul (g.add g))))

lemma zone_paid (law : Laws h r B A n l μ) (card : Fintype.card V ≤ l)
    (field : RoughShortField L B.Tbar B.T) (t : Tight B L n) (pw : 0 ≤ W) :
    Paid h μ (estimate r B A W l n * power n (-(1/1000)))
      (zone h r B U L n mode W) := by
  have pn := zero_lt_one.trans_le t.pn
  obtain ⟨s,u,b,d⟩ := t.loss
  have z (v x y : V) :
      Paid h μ ((slide r B A W n l * 3 + slide r B A W n l * 3)*power n (-(1/1000)))
        (fieldZone h r B U L n mode W v x y) := by
    rw [add_mul,mul_assoc]
    exact Paid.union h (Paid.mono h (paid_watch h law pn field t.fine pw
      (by unfold broad;positivity) t.b v x y) (mul_le_mul' le_rfl b))
      (Paid.mono h (paid_watch h law pn field t.fine pw
      (by unfold thin;positivity) t.t v x y) (mul_le_mul' le_rfl d))
  unfold estimate
  rw [add_mul,mul_assoc,mul_assoc (l:ℝ≥0∞) _ (power ..),mul_assoc (l:ℝ≥0∞) _ (power ..),
    mul_assoc (l:ℝ≥0∞) _ (power ..)]
  refine Paid.union h ?_ (Paid.join h card fun v => Paid.join h card fun x =>
    Paid.join h card (z v x))
  rw [add_mul,mul_assoc ((l+2:ℕ):ℝ≥0∞)]
  exact Paid.mono h (remove_paid h law (by unfold floorV;positivity)) (mul_le_mul' le_rfl
    (add_le_add (mul_le_mul' le_rfl s) (mul_le_mul' le_rfl (mul_le_mul' le_rfl u))))
end Pivot

end
end CoulombR3.Section3.OneChord
