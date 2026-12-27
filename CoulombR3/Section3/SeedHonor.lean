import CoulombR3.Section3.SeedMoves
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

variable {O : Observation r B A D₀ Z M₀ n} {a : Route r H} {η₁ : ℝ}

variable (O : Observation r B A D₀ Z M₀ n) (tab : Tables r B U A d bM n)
include tab

omit tab in
lemma cycle_edge (J : H.coe.Subgraph) {e : Sym2 J.verts} (m : e ∈ cyclic J.coe) :
    embedEdge J e ∈ H.coe.edgeSet := by
  have a : e ∈ J.coe.edgeSet := (Set.Finite.mem_toFinset _).mp (Finset.mem_filter.mp m).1
  rw [Subgraph.edgeSet_coe] at a
  exact J.edgeSet_subset a

lemma allowed_known (J : H.coe.Subgraph) (cut : Option (Sym2 J.verts)) :
    Known fun y => Allowed r B A O.hn (O.hc y) cut := by
  have s := O.surveyed tab
  refine Known.each fun e _ => ?_
  by_cases m : e ∈ cyclic J.coe
  · have t := fixed_edge O.hn O.hc (embedded (edges_iff.mpr (cycle_edge J m)))
    exact (Known.const _).both ((Known.le (s.price t A) (s.number.pow_const _)).both
      (Known.le (s.dprice t) (s.number.pow_const _)))
  simp only [m,false_and];exact Known.const _

lemma honors_known (a : Route r H) :
    Known fun y => Honors B A O.hn (O.hc y) a.q a.mode := by
  have s := O.surveyed tab
  simp only [Route.mode,Honors]
  refine Known.some fun X => Known.some fun Y => ?_
  iterate 8 refine (Known.const _).both ?_
  refine (Known.const _).imp ((Known.const _).imp (Known.some fun e => ?_))
  refine (Known.const _).both ?_
  by_cases m : e ∈ cyclic a.J.coe
  · refine (Known.const _).both (Known.each fun j w => ?_)
    exact Known.le (s.price (fixed_edge O.hn O.hc (embedded (edges_iff.mpr (cycle_edge _ m)))) A)
      (s.price (fixed_edge O.hn O.hc (embedded (edges_iff.mpr (cycle_edge _ w)))) A)
  simp only [m,false_and];exact Known.const _

end
end CoulombR3.Section3.Specification
