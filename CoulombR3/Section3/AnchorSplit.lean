import CoulombR3.Section3.AnchorAccurate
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


variable {u v a₀ ρ ρ₀ t₁ t₂ c₀ : ℝ} {f : R3 → R3}

variable {X Y W' : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace W']
    {ξ : I} {ν₁ : I → Measure RoughPin} {μ : Measure X} {ρ₁ : Measure Y}
    {f₁ : X → ℝ≥0∞} {K₁ K₂ : ℝ≥0∞}

abbrev Others (i : I) := {j : I // ¬ j = i}
def rest (ν₁ : I → Measure RoughPin) (i : I) := Measure.pi fun j : Others i => ν₁ j.val

instance [∀ i, IsFiniteMeasure (ν₁ i)] : IsFiniteMeasure (rest ν₁ ξ) := by
  unfold rest;infer_instance

def divide (i : I) : (I → RoughPin) ≃ᵐ RoughPin × (Others i → RoughPin) :=
  (MeasurableEquiv.piEquivPiSubtypeProd (fun _ => RoughPin) (· = i)).trans
    ((MeasurableEquiv.piUnique _).prodCongr (MeasurableEquiv.refl _))

def merge (i : I) (x : RoughPin) (p : Others i → RoughPin) := (divide i).symm (x,p)

lemma divide_mp [∀ i, IsFiniteMeasure (ν₁ i)] (i : I) :
    MeasurePreserving (divide i) (Measure.pi ν₁) ((ν₁ i).prod (rest ν₁ i)) := by
  let _ : Fintype {j : I // j = i} := Subtype.fintype _
  have f := measurePreserving_piEquivPiSubtypeProd (α:=fun _ => RoughPin) ν₁ (· = i)
  have g := measurePreserving_piUnique (X:=fun _ => RoughPin)
    (fun j : {j : I // j = i} => ν₁ j.val)
  exact (g.prod (MeasurePreserving.id (rest ν₁ i))).comp f

lemma divide_at (i : I) (p : I → RoughPin) :
    divide i p = (p i,fun j => p j.val) := rfl
lemma merge_same (i : I) (x : RoughPin) (p : Others i → RoughPin) :
    merge i x p i = x := congrArg Prod.fst ((divide i).apply_symm_apply (x,p))
lemma merge_other (i : I) (x : RoughPin) (p : Others i → RoughPin) (j : Others i) :
    merge i x p j.val = p j :=
  congrFun (congrArg Prod.snd ((divide i).apply_symm_apply (x,p))) j
lemma merge_all (i : I) (p : I → RoughPin) :
    merge i (p i) (fun j => p j.val) = p := (divide i).symm_apply_apply p
lemma merge_m {x : X → RoughPin} {p : X → Others ξ → RoughPin}
    (mx : Measurable x) (mp : Measurable p) :
    Measurable (fun y => merge ξ (x y) (p y)) :=
  (divide ξ).symm.measurable.comp (mx.prodMk mp)

lemma split_integral [∀ i, IsFiniteMeasure (ν₁ i)] {F : Config I → ℝ≥0∞} (m : Measurable F)
    (i : I) :
    ∫⁻ p, F p ∂((Measure.pi ν₁).prod volume) =
      ∫⁻ x, ∫⁻ p, ∫⁻ z, F (merge i x p,z) ∂volume ∂rest ν₁ i ∂ν₁ i := by
  rw [lintegral_prod _ m.aemeasurable]
  have q : Measurable (fun p => ∫⁻ z, F (p,z) ∂volume) := m.lintegral_prod_right'
  rw [←(divide_mp (ν₁:=ν₁) i).symm.lintegral_comp q]
  exact lintegral_prod _ (q.comp (divide i).symm.measurable).aemeasurable

end
end CoulombR3.Section3.Anchor
