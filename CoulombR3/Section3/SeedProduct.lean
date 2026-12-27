import CoulombR3.Section3.SeedArrays
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace CoulombR3.Section3.Specification
open Section1 Section2 SimpleGraph Section2.Sync FirstEquality
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] {G D : SimpleGraph V} {m k n : ℕ} {N M ζ x : ℝ} {w : Sym2 V → ℝ}






open Section2.Particles Diagonal Orbit Coordinates PinMoment Coordinates.Range Reduction.Blocks
open Coordinates.Replay
variable {P : GroupSystem n} {H : Full n} {B : ExtendedBackground} {A b₀ : ℝ}
  {i j : ℕ} {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {r : Coordinates.Range}
  {q : Branch H} {m₀ : Mode H} {J : H.coe.Subgraph}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine

open Repeat Reduction
variable {ε D₀ Z : ℝ} {ξ : J.verts} {cut : Option (Sym2 J.verts)}

open TreeVolume
variable {U : Pins.Calibration} {d bM : ℝ} {b : ℕ} {x₀ : H.verts}
  {o : Orientation q} {v : TreeVolume.Times q} {τ : State n → ℝ}
  {μ : Sym2 (Fin n) → Measure ℝ} [∀ e, IsFiniteMeasure (μ e)]

open Restoration
variable {F₀ : Set (Sym2 (Fin n))} {S₀ : Set (Sym2 H.verts)}
  {use : Set (Ed q)} {u : TreeVolume.Times q → H.verts → ℝ}
  {R : Set (State n × TreeVolume.Times q)} {f : State n × TreeVolume.Times q → ℝ≥0∞}
  {t₀ : H.verts → ℝ} {s : ℝ}

variable {ask : GroupSystem n → TreeVolume.Times q → Prop} {K : ℝ≥0∞}
    {E₀ : Set (Config (Ed q))} {M₀ r₀ : ℕ}

variable {anchor : (Ed q → RoughPin) → ℝ} {j₀ : ℕ}

variable {E : Set (State n × Pins.Times n)} {y : State n} {p : 3 ≤ (n:ℝ)}
    {L : ℝ} {g : ℕ} {t : Pins.Times n}


variable {D : Full n} {b₁ η : ℝ} {R₁ : ℕ}
variable {I₀ : Full n} {f₀ : Sym2 (Fin n) → LocalEdge P}

variable {tree : q.tree.IsTree} {root : x₀ ∈ J.verts}
    {a : Ed q → RoughPin} {z : PhasePoint} {ρ : Ed q → Measure RoughPin}

def split (l : Held tree J) (away : Away o x₀) (root : x₀ ∈ J.verts) :
    (Ed q → RoughPin) ≃ᵐ (PinsIn q J × PinsOut J) :=
  (MeasurableEquiv.piEquivPiSubtypeProd (fun _ => RoughPin) (localEdge q J)).trans
    ((MeasurableEquiv.refl _).prodCongr
      (MeasurableEquiv.piCongrLeft (fun _ => RoughPin) (freeIndex l away root)).symm)

lemma split_apply (l : Held tree J) (away : Away o x₀) (root : x₀ ∈ J.verts) (a : Ed q → RoughPin) :
    split l away root a = (inner J a,outer tree root a) := by
  apply Prod.ext
  · rfl
  funext j
  rfl

lemma join_eq (l : Held tree J) (away : Away o x₀) (root : x₀ ∈ J.verts) :
    combine (J:=J) tree o x₀ = (split l away root).symm := by
  funext x
  apply (split l away root).injective
  rw [MeasurableEquiv.apply_symm_apply,split_apply,project_combine l away]

abbrev internalFee (J : H.coe.Subgraph) (ρ : Ed q → Measure RoughPin) :=
  Measure.pi (fun j : Core q J => ρ j.val)

lemma preserving (l : Held tree J) (away : Away o x₀) (root : x₀ ∈ J.verts)
    (ρ : Ed q → Measure RoughPin) [∀ j, IsFiniteMeasure (ρ j)] :
    MeasurePreserving (combine (J:=J) tree o x₀)
      ((internalFee J ρ).prod (Measure.pi fun y => ρ (freeEdge tree x₀ root y))) (Measure.pi ρ) := by
  rw [join_eq l away root]
  apply MeasurePreserving.symm
  have a := measurePreserving_piEquivPiSubtypeProd ρ (localEdge q J)
  have b := measurePreserving_piCongrLeft (fun j => ρ j.val) (freeIndex l away root)
  exact ((MeasurePreserving.id (internalFee J ρ)).prod (MeasurePreserving.symm _ b)).comp a

end
end CoulombR3.Section3.Specification
