import CoulombR3.Section3.ConfirmJoin
open Set MeasureTheory Function Filter
open scoped Classical Topology NNReal ENNReal ContDiff Interval
namespace CoulombR3.Section3.TwoChords
open Section1 Section2 SimpleGraph Section2.Sync TreeVolume
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 80000
variable {B : ExtendedBackground} {L : RoughSpatialField} {data : RoughFieldData B.Tbar B.T}
open Section2.Particles Diagonal Orbit TreeVolume.Kick FirstEquality
open PinMoment
open CoreGraph Lag Spread Residence


variable {V : Type} [Fintype V] [DecidableEq V] {G D : SimpleGraph V}
    {x y z u v : V} {S T : Finset V} {e f : Sym2 V} {E H F : Finset (Sym2 V)}
    {n k : ℕ} {τ : Sym2 V → ℝ} {p q Q r₀ R C K A b t s d μ : ℝ}
    {r : Coordinates.Range} {U : Pins.Calibration} {P : GroupSystem n}
    {L₁ : TwoChords.Scene B V} {Z : V → PhasePoint} {Y : V → ℝ → PhasePoint}
    {X W : ℝ → PhasePoint}
    {Ω : Type} [MeasurableSpace Ω] {α β γ : ℝ≥0∞}

namespace Paper

variable {l : Level n K μ C} {O : Set (Fin n)} {o : Option (LocalEdge P)}
    {a : V → Fin n} {w : Grid n V} {M : TwoChords.Model V}

variable {I W₀ D₀ : Type} [Fintype I]

variable {h : Slots G I} {α₀ β₀ : I → ℝ≥0∞} {t₀ : I → ℝ}

open Anchor
variable {g : Frame D I} {X₀ : ℝ → Anchor.Pair}


variable {J : Type} [Fintype J] {h₂ : Slots G (I ⊕ Fin 2)}
    {ρ : I → RoughPin → ℝ≥0∞} {u₀ : I → ℝ} {p₀ : I → RoughPin}
    {F₀ : (V → PhasePoint) → (Sym2 V → ℝ) → ℝ≥0∞}


def clocks (p : I → RoughPin) (i : I) := (p i).1
lemma clocks_m : Measurable (clocks (I:=I)) := Measurable.of_eval fun i => (measurable_pi_apply i).fst

def deposit (ρ : I → RoughPin → ℝ≥0∞) (p : I → RoughPin) := ∏ i, ρ i (p i)

def excess (a b : ℝ≥0∞) := if a = 0 then (⊤ : ℝ≥0∞) else b / a

lemma excess_m {a b : Ω → ℝ≥0∞} (u : Measurable a) (v : Measurable b) :
    Measurable (fun t => excess (a t) (b t)) :=
  Measurable.ite (u (measurableSet_singleton 0)) measurable_const (v.div u)

lemma excess_mul (a b : ℝ≥0∞) : a * excess a b ≤ b := by
  unfold excess
  split
  next eq => simp [eq]
  exact ENNReal.mul_div_le

lemma excess_le (fin : α ≠ ⊤) (h : α ≠ 0 → α * β ≤ γ) :
    β ≤ excess α γ := by
  unfold excess
  split
  · exact le_top
  next m =>
    rw [ENNReal.le_div_iff_mul_le (.inl m) (.inl fin),mul_comm]
    exact h m

lemma split_left {F : (I → RoughPin) → ℝ≥0∞} (m : ∀ i, Measurable (ρ i))
    (fin : ∀ i y, ρ i y ≠ ⊤) (f : Measurable F) :
    (∫⁻ p, F p ∂Measure.pi (pinLaw ρ)) =
      ∫⁻ t, ∫⁻ z, deposit ρ (stitch t z) * F (stitch t z) := by
  let e := MeasurableEquiv.arrowProdEquivProdArrow ℝ PhasePoint I
  have h : MeasurePreserving e.symm (volume.prod volume)
      (Measure.pi fun _ => volume) :=
    (measurePreserving_arrowProdEquivProdArrow ℝ PhasePoint I (fun _ => volume)
      (fun _ => volume)).symm e
  unfold pinLaw
  rw [density_pi (fun _ => volume) ρ m fin,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_tensor m) f]
  refine (h.lintegral_comp ((measurable_tensor m).mul f)).symm.trans ?_
  exact lintegral_prod _ (((measurable_tensor m).mul f).comp e.symm.measurable).aemeasurable

def inSpan (B : ExtendedBackground) (t : I → ℝ) := ∀ i, t i ∈ Kick.span B
lemma inSpan_m (B : ExtendedBackground) : MeasurableSet {t : I → ℝ | inSpan B t} :=
  Known.all fun i => (measurable_pi_apply i) measurableSet_Icc

end Paper

end
end CoulombR3.Section3.TwoChords
