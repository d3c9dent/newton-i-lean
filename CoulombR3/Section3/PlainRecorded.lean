import CoulombR3.Section3.PlainWritten
import CoulombR3.Section3.PlainMarkov
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace CoulombR3.Section3.FirstEquality
open Section1 Section2 SimpleGraph Section2.Sync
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

variable {a : Ticket r g H}

variable {f₀ : Sym2 (Fin n) → LocalEdge P}

variable {S : Set (State n)}

variable {a₁ T : ℝ}

structure Tables (r : Coordinates.Range) (B : ExtendedBackground) (U : Pins.Calibration)
    (A d bM : ℝ) (n : ℕ) : Prop where
  ap : 0 < A
  tab : ∀ P : GroupSystem n, r.Prefixes B A P → Pins.Timetable P B U r.base A d bM

namespace Observation
variable (w : Observation r B A D₀ Z M₀ n)

lemma surveyed (t : Tables r B U A d bM n) : Surveyed B U r A d bM w.P := by
  have u := fun y => t.tab (w.P y) (w.good y).pref
  refine ⟨⟨w.hn,fun y => physical (w.good y).pref.first,fun y => (u y).maxTime,?_,?_⟩,
    fun y => (w.good y).pref,u,t.ap⟩
  · rw [funext w.start]; exact measurable_subtypeVal
  · rw [←funext w.stop]; exact w.clock.comp measurable_subtypeVal

lemma baseB (t : Tables r B U A d bM n) (a : Ticket r g H) (k : ℕ) :
    Known fun x => baseRequest a B U A k w.hn (w.hc x) := by
  have u := w.surveyed t
  unfold baseRequest
  refine (u.gapB H a.i).both ((u.resultB a.q a.sound k a.i .plain (Known.const _)).both ?_)
  refine Known.both (Known.each fun j _ => (u.smallB j).iff (Known.const _)) (Known.each ?_)
  intro j m
  have v := SimpleGraph.edgeSet_mono (a.sub.trans a.span) m
  exact (Known.const _).imp ((u.matchesB v (r.q a.i)).iff (Known.const _))

theorem recorded (t : Tables r B U A d bM n) (ε : ℝ) (k b : ℕ) :
    w.Recorded U bM d ε k b := by
  intro g H a
  have u := w.surveyed t
  have v : Known fun x => w.picked ε H x :=
    u.pooledB D₀ Z ε ⊥ H (fun _ => (n:ℝ)^(-4/(r.K:ℝ)))
  have m : Known fun z : w.S × Pins.Times n =>
      z.2 ∈ a.times B U A d bM Z k b w.hn (w.hc z.1) :=
    (u.along Prod.fst measurable_fst).eligibleB (c:=fun z => w.hc z.1) (hn:=w.hn)
      H measurable_snd Z k b a.request (fun _ _ _ => MeasurableSet.univ)
  exact (v.comp measurable_fst).both (((w.baseB t a k).comp measurable_fst).both m)

end Observation

end
end CoulombR3.Section3.FirstEquality
