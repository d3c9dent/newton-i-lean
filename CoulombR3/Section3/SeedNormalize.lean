import CoulombR3.Section3.SeedSection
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

def probability (μ : Measure ℝ) := (μ univ)⁻¹ • μ

lemma normalized {μ : Measure ℝ} [IsFiniteMeasure μ] (h : μ univ ≠ 0) :
    IsProbabilityMeasure (probability μ) :=
  ⟨by rw [probability,smul_apply,smul_eq_mul,ENNReal.inv_mul_cancel h (measure_ne_top _ _)]⟩

lemma rebuild {μ : Measure ℝ} [IsFiniteMeasure μ] (h : μ univ ≠ 0) :
    μ univ • probability μ = μ := by
  rw [probability,smul_smul,ENNReal.mul_inv_cancel h (measure_ne_top _ _),one_smul]

lemma product_prob (μ : I → Measure ℝ) [∀ j, IsFiniteMeasure (μ j)]
    (h : ∀ j, μ j univ ≠ 0) :
    Measure.pi μ = (∏ j, μ j univ) • Measure.pi (fun j => probability (μ j)) := by
  have : ∀ j, IsProbabilityMeasure (probability (μ j)) := fun j => normalized (h j)
  apply Measure.pi_eq
  intro s _
  rw [smul_apply,smul_eq_mul,Measure.pi_pi,← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun j _ => congrArg (fun m : Measure ℝ => m (s j)) (rebuild (h j))

def stitch (q : Branch H) (a : TreeVolume.Times q × (Rest (label q) → ℝ)) : Pins.Times n :=
  fun j => if h : j ∈ Set.range (label q) then a.1 h.choose else a.2 ⟨j,h⟩

lemma stitch_meas (q : Branch H) : Measurable (stitch q) := by
  apply measurable_pi_iff.mpr; intro j
  unfold stitch
  split
  · exact (measurable_pi_apply _).comp measurable_fst
  exact (measurable_pi_apply _).comp measurable_snd

lemma stitch_split (q : Branch H) (t : Pins.Times n) :
    stitch q (FirstEquality.split (label q) t) = t := by
  funext j
  unfold stitch
  split
  · rename_i h; exact congrArg t h.choose_spec
  rfl

lemma project_stitch (q : Branch H) (v : TreeVolume.Times q) (w : Rest (label q) → ℝ) :
    project q (stitch q (v,w)) = v := by
  funext j
  have h : label q j ∈ Set.range (label q) := ⟨j,rfl⟩
  unfold project stitch
  rw [comp_apply,dite_eq_left h]
  exact congrArg v (label_injective q h.choose_spec)

end
end CoulombR3.Section3.Specification
