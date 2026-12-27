import CoulombR3.Section3.SeedMajor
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

variable {G₀ : Config (Core q J) → ℝ≥0∞} {K₀ : ℝ≥0∞}

def slicePins (tree : q.tree.IsTree) (o : Orientation q) (x : H.verts)
    (E : Set (Config (Ed q))) (z : PhasePoint) (a : PinsIn q J) : Set (PinsOut J) :=
  {u | (combine tree o x (a,u),z) ∈ E}

theorem join_fee (l : Held tree J) (away : Away o x₀) (root : x₀ ∈ J.verts)
    (ρ : Ed q → Measure RoughPin) [∀ j, IsFiniteMeasure (ρ j)]
    (m : MeasurableSet E₀) (mg : Measurable G₀)
    (cost : ∀ (z : PhasePoint) (a : PinsIn q J),
       (Measure.pi fun y => ρ (freeEdge tree x₀ root y)) (slicePins tree o x₀ E₀ z a) ≤ K₀) :
    integrate ρ (E₀.indicator (G₀ ∘ focus J)) ≤ K₀ * integrate (fun e => ρ e.val) G₀ := by
  have pr := preserving l away root ρ
  have mm := (mg.comp focus_meas).indicator m
  unfold integrate
  rw [lintegral_prod_symm _ mm.aemeasurable,lintegral_prod_symm G₀ mg.aemeasurable,
    ← lintegral_const_mul K₀ mg.lintegral_prod_left']
  refine lintegral_mono fun z => ?_
  have mz : Measurable (fun a => E₀.indicator (G₀ ∘ focus J) (a,z)) :=
    mm.comp (measurable_id.prodMk measurable_const)
  have mv : Measurable (fun a : PinsIn q J × PinsOut J => E₀.indicator (G₀ ∘ focus J)
      (combine tree o x₀ a,z)) := mz.comp pr.measurable
  have mw : Measurable (fun a : PinsIn q J => G₀ (a,z)) :=
    mg.comp (measurable_id.prodMk measurable_const)
  rw [← pr.lintegral_comp mz,lintegral_prod _ mv.aemeasurable,← lintegral_const_mul K₀ mw]
  refine lintegral_mono fun a => ?_
  let U := slicePins tree o x₀ E₀ z a
  have hu : MeasurableSet U :=
    m.preimage ((pr.measurable.comp (measurable_const.prodMk measurable_id)).prodMk measurable_const)
  have eq : (fun v : PinsOut J => E₀.indicator (G₀ ∘ focus J) (combine tree o x₀ (a,v),z)) =
      U.indicator (fun _ => G₀ (a,z)) := by
    ext1 v
    by_cases t : (combine tree o x₀ (a,v),z) ∈ E₀
    · have e := congrArg Prod.fst (project_combine l away root (a,v))
      rw [Set.indicator_of_mem t,Set.indicator_of_mem (show v ∈ U from t)]
      exact congrArg (fun j => G₀ (j,z)) e
    rw [Set.indicator_of_notMem t,Set.indicator_of_notMem (show v ∉ U from t)]
  rw [eq,lintegral_indicator hu,setLIntegral_const,mul_comm]
  exact mul_le_mul_left (cost z a) _

end
end CoulombR3.Section3.Specification
