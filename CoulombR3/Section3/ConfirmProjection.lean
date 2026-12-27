import CoulombR3.Section3.ConfirmUpper
import CoulombR3.Section3.ConfirmLower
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


open ProbabilityTheory

lemma marginal (ν : I → Measure ℝ) [∀ i, IsProbabilityMeasure (ν i)]
    {i : J → I} (u : Injective i)
    {d : J → ℝ → ℝ≥0∞} (m : ∀ j, Measurable (d j)) (f : ∀ j t, d j t ≠ ⊤)
    (law : ∀ j, ν (i j) = volume.withDensity (d j)) :
    (Measure.pi ν).map (fun p j => p (i j)) =
      volume.withDensity (fun y => ∏ j, d j (y j)) := by
  have a := iIndepFun_pi (μ:=ν) (X:=fun _ => id) (fun _ => aemeasurable_id)
  have b := a.precomp u
  refine (b.map_fun_eq_pi_map (fun j => (measurable_pi_apply _).aemeasurable)).trans ?_
  refine Eq.trans ?_ (density_pi (fun _ => volume) d m f)
  congr 1
  exact funext fun j => (measurePreserving_eval ν (i j)).map_eq.trans (law j)

lemma projection {ν : Measure Ω} {T : Set Ω} {t : Ω → J → ℝ}
    {u f : (J → ℝ) → ℝ≥0∞}
    (mt : Measurable t) (mu : Measurable u) (mf : Measurable f)
    (law : ν.map t = volume.withDensity u) (finite : β ≠ ⊤)
    (payment : β ≠ 0 → ∀ x ∈ T, u (t x) ≠ 0 → β * u (t x) ≤ α * f (t x)) :
    ν T ≤ excess β (α * ∫⁻ y, f y) := by
  apply excess_le finite
  intro p
  let S := {y | β * u y ≤ α * f y}
  have ms : MeasurableSet S :=
    measurableSet_le (measurable_const.mul mu) (measurable_const.mul mf)
  have sub : T ⊆ t ⁻¹' S := by
    intro x h
    by_cases z : u (t x) = 0
    · show β * u (t x) ≤ α * f (t x)
      rw [z,mul_zero];exact bot_le
    exact payment p x h z
  refine (mul_le_mul' le_rfl (measure_mono sub)).trans ?_
  rw [← Measure.map_apply mt ms,law,withDensity_apply _ ms,←lintegral_const_mul _ mu,
    ←lintegral_const_mul _ mf]
  exact (setLIntegral_mono' ms (fun y hy => show β * u y ≤ α * f y from hy)).trans
    (setLIntegral_le_lintegral _ _)
end Paper

end
end CoulombR3.Section3.TwoChords
