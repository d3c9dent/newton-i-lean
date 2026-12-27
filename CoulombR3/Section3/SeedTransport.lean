import CoulombR3.Section3.SeedSeat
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

variable {a : Route r H} {T : Set (Pins.Times n)} {v₀ : Pins.Request n} {W : ℝ}

variable {b₂ : ℝ≥0∞}

variable {O : Observation r B A D₀ Z M₀ n}

lemma normalize_ae {X : Type} [MeasurableSpace X] (μ : Measure X)
    {k : ℝ≥0∞} (h : k ≠ 0) : μ ≪ k • μ := by
  intro s g
  rw [smul_apply,smul_eq_mul] at g
  exact (mul_eq_zero.mp g).resolve_left h

lemma clocks_pos (w : Request r B A ε D₀ Z b₀ k i hn hc m₀) (ap : 0 < A)
    (j : Sym2 (Fin n)) : clocks B A hn hc j univ ≠ 0 := by
  intro u
  have f : 0 < (clocks B A hn hc j univ).toReal := positive_request ap w j
  simp [u] at f

lemma fibers_cover (w : Request r B A ε D₀ Z b₀ k i hn hc m₀) (ap : 0 < A)
    (span : q.tree ≤ H.coe) (h : covering q E R (history P 0)) (me : MeasurableSet E)
    (mr : MeasurableSet R) (eq : τ (history P 0) = P.t₁) (o : Orientation q) :
    ∀ᵐ v ∂Measure.pi (omega B A τ o (history P 0)),
      ∀ᵐ t ∂probabilities q (clocks B A hn hc), (history P 0,stitch q (v,t)) ∈ E →
        (history P 0,v) ∈ R := by
  let y := history P 0
  let μ := clocks B A hn hc
  let ν (j : Rest (label q)) := Pins.along H μ j.val
  have fi : ∀ j, IsFiniteMeasure (μ j) := clocks_finite w
  have pn (j : Rest (label q)) : ν j univ ≠ 0 := by
    by_cases z : j.val ∈ H.edgeSet
    · simpa [ν,Pins.along,z,μ] using clocks_pos w ap j.val
    simp [ν,Pins.along,z]
  have f₁ : ∀ j, IsFiniteMeasure (ν j) := fun j => by unfold ν;infer_instance
  have f₂ : ∀ j, IsProbabilityMeasure (probability (ν j)) := fun j => normalized (pn j)
  have f₃ : IsProbabilityMeasure (probabilities q μ) := by
    change IsProbabilityMeasure (Measure.pi (fun j => probability (ν j))); infer_instance
  let π := Measure.pi (omega B A τ o y)
  let test (z : TreeVolume.Times q × (Rest (label q) → ℝ)) :=
    (y,stitch q z) ∈ E → (y,z.1) ∈ R
  have b : MeasurableSet {z | test z} :=
    ((show Known fun z => (y,stitch q z) ∈ E from
      me.preimage (measurable_const.prodMk (stitch_meas q))).imp
        (mr.preimage (measurable_const.prodMk measurable_fst)))
  have a : Pins.along H μ ∘ label q = omega B A τ o y :=
    (show Pins.along H μ ∘ label q = μ ∘ label q from
      funext fun e => by simp [Pins.along,mem_label span e]).trans (orient_time w eq o)
  have t := split_law (label_injective q) (Pins.along H μ)
  have l : ∀ᵐ z ∂(Measure.pi (Pins.along H μ)).map (FirstEquality.split (label q)), test z := by
    rw [ae_map_iff t.measurable.aemeasurable b]
    filter_upwards [((dominated w).ae_le h)] with z v
    unfold test
    rw [stitch_split]; exact v
  rw [t.map_eq,a] at l
  change ∀ᵐ z ∂π.prod (Measure.pi ν), test z at l
  rw [product_prob _ pn,Measure.prod_smul_right] at l
  exact Measure.ae_ae_of_ae_prod (l.filter_mono (normalize_ae (π.prod (probabilities q μ))
    (Finset.prod_ne_zero_iff.mpr (fun i _ => pn i))).ae_le)

end
end CoulombR3.Section3.Specification
