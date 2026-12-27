-- Adapted from CoulombR3/Section3/SpreadPrune.lean for Newton-I §8.7.
import NewtonI.Spread.Flow
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace NewtonI.Spread
open CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section3 SimpleGraph
open CoulombR3.Section2.Sync FirstEquality Specification
open CoulombR3.Section3.Spread
open VelocityTest hiding gain gain_one gain_pos forward backward still start start' smooth atTime root_eq child
open CoulombR3.Section3.Lag (Circuit charge_pair box content box_mem box_m ball_eq box_eq sphere bounded_box slice_box update_mp patch Branches triangular)
open NewtonI.Lag
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] {G D : SimpleGraph V} {m k n : ℕ} {N M ζ x : ℝ} {w : Sym2 V → ℝ}

open TreeVolume
variable {B : Coarse.Kit} {L : RoughSpatialField} {C R D₁ a b : ℝ}
    {data : RoughFieldData B.Tbar B.T} {p q τ : V → ℝ} {P : V → PhasePoint}
    {F : V → V} {s : Finset V} {K : ℝ≥0∞} {X : Type} [MeasureSpace X]
    [SigmaFinite (volume : Measure X)]

def skim (s : Finset V) (x : V → X) : s → X := fun i => x i

lemma skim_m (s : Finset V) : Measurable (skim (X:=X) s) :=
  Measurable.of_eval (fun i : s => measurable_pi_apply i.val)

set_option maxHeartbeats 270000 in
lemma trim (s : Finset V) (f : (s → X) → ℝ≥0∞) (g : V → X → ℝ≥0∞)
    (mf : Measurable f) (mg : ∀ i, Measurable (g i)) :
    (∫⁻ x : V → X, f (skim s x) * ∏ i : {i // i ∉ s}, g i.val (x i.val)) =
      (∫⁻ y : s → X, f y) * ∏ i : {i // i ∉ s}, ∫⁻ z : X, g i.val z := by
  let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : V => X) (· ∈ s)
  let h := fun j : {i // i ∉ s} => g j.val
  let u (y : {i // i ∉ s} → X) := ∏ j, h j (y j)
  have m : Measurable u := measurable_tensor (f:=h) (fun i => mg i.val)
  have w := volume_preserving_piEquivPiSubtypeProd (fun _ : V => X) (· ∈ s)
  change (∫⁻ x : V → X, f (e x).1 * u (e x).2) = _
  have b := w.lintegral_comp_emb e.measurableEmbedding
    (fun x : (s → X) × ({i // i ∉ s} → X) => f x.1 * u x.2)
  refine b.trans ?_
  rw [Measure.volume_eq_prod,lintegral_prod_mul mf.aemeasurable m.aemeasurable]
  apply congrArg₂ (· * ·)
  · apply congrArg (fun μ => ∫⁻ y, f y ∂μ)
    exact congrArg (fun t : Fintype s => @Measure.pi s (fun _ => X) t _ (fun _ => volume))
      (Subsingleton.elim _ _)
  exact tensor (fun _ => volume) h (fun j => mg j.val)

structure Loop (V : Type) [Fintype V] [DecidableEq V] where
  pred : V → V
  rim : Finset V
  circ : Circuit rim
  step : ∀ i : rim, pred i = (circ.pred i).val
  rest : Branches pred rimᶜ

def leaf (C : ℝ) := ENNReal.ofReal (C^8 * unitBallVolumeR3^2)

lemma atom_cost (c : 1 ≤ C) (pa : 0 < a) (pb : 0 < b) (m : b ≤ C) :
    ∫⁻ z, atom C a b z ≤ leaf C := by
  have h : 0 < C := by linarith
  unfold atom
  rw [lintegral_indicator_const box_m,box_eq (by positivity) (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  unfold content
  calc
    _ = C^6*b^2*unitBallVolumeR3^2 := by field_simp
    _ ≤ C^6*C^2*unitBallVolumeR3^2 := by gcongr
    _ = _ := by ring

end
end NewtonI.Spread
