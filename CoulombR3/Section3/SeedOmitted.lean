import CoulombR3.Section3.SeedNormalize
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

def probabilities (q : Branch H) (μ : Sym2 (Fin n) → Measure ℝ) :=
  Measure.pi (fun j : Rest (label q) => probability (Pins.along H μ j.val))

def omittedIntegral (q : Branch H) (μ : Sym2 (Fin n) → Measure ℝ) (L : Set (Pins.Times n))
    (v : TreeVolume.Times q) :=
  probabilities q μ {w | stitch q (v,w) ∈ L}

lemma joint_projection (span : q.tree ≤ H.coe) (μ : Sym2 (Fin n) → Measure ℝ)
    [∀ j, IsFiniteMeasure (μ j)] (p : ∀ j, μ j univ ≠ 0)
    {L : Set (Pins.Times n)} (m : MeasurableSet L) :
    Pins.timeProduct μ H L = (∏ e ∈ omitted q, μ e univ) *
      ∫⁻ v, omittedIntegral q μ L v ∂Measure.pi (μ ∘ label q) := by
  have a : Pins.along H μ ∘ label q = μ ∘ label q :=
    funext fun e => by simp [Pins.along,mem_label span e]
  have t := split_law (label_injective q) (Pins.along H μ)
  have e := t.measure_preimage (m.preimage (stitch_meas q)).nullMeasurableSet
  rw [← preimage_comp,show stitch q ∘ FirstEquality.split (label q) = id from
    funext (stitch_split q),preimage_id,a,Measure.prod_apply (m.preimage (stitch_meas q))] at e
  rw [Pins.timeProduct,e,← mass_rest q]
  have non (j : Rest (label q)) : Pins.along H μ j.val univ ≠ 0 := by
    by_cases z : j.val ∈ H.edgeSet
    · simpa [Pins.along,z] using p j.val
    simp [Pins.along,z]
  rw [product_prob _ non,← lintegral_const_mul' _ _
    (ENNReal.prod_ne_top fun _ _ => measure_ne_top _ _)]
  exact lintegral_congr fun v => by rw [smul_apply,smul_eq_mul];rfl

end
end CoulombR3.Section3.Specification
