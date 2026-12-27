import CoulombR3.Section3.SeedWeighted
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

def portion (B : ExtendedBackground) (A : ℝ) (τ : State n → ℝ) (o : Orientation q)
    (R : Set (State n × TreeVolume.Times q)) (f : State n × TreeVolume.Times q → ℝ≥0∞)
    (y : State n) := ∫⁻ t, R.indicator f (y,t) ∂Measure.pi (omega B A τ o y)

theorem portion_meas (p : 0 < (n:ℝ)) (B : ExtendedBackground) (A : ℝ)
    (m : Measurable τ) (o : Orientation q) (mr : MeasurableSet R) (h : Measurable f) :
    Measurable (portion B A τ o R f) := by
  have eq : portion B A τ o R f =
      fun y => ∫⁻ t, R.indicator (weighed B A τ o f) (y,t) ∂volume := by
    funext y
    unfold portion
    let d : Ed q → ℝ → ℝ≥0∞ := fun e t => density B A τ (o.child e) (o.father e) (y,t)
    have md (e) : Measurable (d e) :=
      (density_meas p B A m _ _).comp (measurable_const.prodMk measurable_id)
    have e : Measure.pi (omega B A τ o y) =
        volume.withDensity (fun v : Times q => ∏ e, d e (v e)) :=
      density_pi (fun _ => volume) d md (fun _ _ => density_fin _ _ _ _ _ _)
    have mf : Measurable (fun t => R.indicator f (y,t)) :=
      (h.indicator mr).comp (measurable_const.prodMk measurable_id)
    rw [e,lintegral_withDensity_eq_lintegral_mul _ (measurable_tensor md) mf]
    apply lintegral_congr
    intro t
    simp only [Pi.mul_apply]
    by_cases a : (y,t) ∈ R
    · rw [indicator_of_mem a, indicator_of_mem a]; rfl
    rw [indicator_of_notMem a, indicator_of_notMem a,mul_zero]
  rw [eq]
  exact Measurable.lintegral_prod_right ((weighed_meas p B A m o h).indicator mr)

end
end CoulombR3.Section3.Specification
