import CoulombR3.Section3.SeedHonor
import CoulombR3.Section3.SeedOriginal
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

theorem recorded (a : Route r H) (ε b₀ η : ℝ) (k : ℕ) :
    Known fun y => AdmissibleRoute r B U A ε D₀ Z b₀ η k a O.hn (O.hc y) := by
  have s := O.surveyed tab
  have hz : Known fun y =>
      H ∈ Pins.underlying (select r B A ε D₀ Z (labels O.hn (O.hc y)) (a.J.map H.hom)) :=
    s.pooledB D₀ Z ε _ _ (fun _ => (n:ℝ)^(-4*r.α))
  unfold AdmissibleRoute
  refine hz.both ?_
  refine (terminal_known O tab _ _ _ _).both ?_
  refine (s.gapB (hn:=O.hn) (c:=O.hc) H a.i).both ?_
  refine (s.resultB a.q a.sound k a.i a.mode (honors_known O tab a)).both ?_
  refine Known.both (Known.each fun j _ => (s.smallB j).iff (Known.const _)) ?_
  refine Known.both (Known.each ?_) (allowed_known O tab a.J a.cut)
  intro j h
  have v := SimpleGraph.edgeSet_mono (a.sub.trans a.span) h
  exact (Known.const _).imp ((s.matchesB v (r.q a.i)).iff (Known.const _))

omit tab
namespace Route
def free (a : Route r H) : Pins.Request n := ⟨a.i,∅,fun _ => univ,a.q.order.paths⟩

def useTimes (_a : Route r H) (B : ExtendedBackground) (U : Pins.Calibration)
    (A d bM Z : ℝ) (k b : ℕ) (hn : 3 ≤ n) (hc : P.cls = fun _ => 0)
    (t : Pins.Request n) :=
  Pins.eligible B U r.base A d bM (labels hn hc) H
    (by exact_mod_cast hn) Z r.g k b r.ν t

def Legal (a : Route r H) (B : ExtendedBackground) (U : Pins.Calibration)
    (A : ℝ) (k b : ℕ) (hn : 3 ≤ n) (hc : P.cls = fun _ => 0) (v : Pins.Request n) :=
  v.slot = a.i ∧ v.sync = a.q.order.paths ∧
    Pins.Valid B U r.base A (labels hn hc) H r.g k b r.ν v

lemma Compatible.free_ok (f : a.Compatible B U A ε D₀ Z b₀ k hn hc) (b : ℕ) :
    a.Legal B U A k b hn hc a.free :=
  ⟨rfl,rfl,a.slot,f.1.gap,by simp [free],by simp [free]⟩

lemma Legal.sub {v : Pins.Request n} (h : a.Legal B U A k b hn hc v) :
    a.useTimes B U A d bM Z k b hn hc v ⊆ a.useTimes B U A d bM Z k b hn hc a.free := by
  intro t ht
  refine ⟨fun j m => ⟨?_,(ht.1 j m).2⟩,ht.2⟩
  have z := Pins.cut_spec h.2.2 m (ht.1 j m).1
  simp only [Pins.cut,Pins.restricted,Pins.governed,free,Finset.notMem_empty,
    ↓reduceIte,mem_inter_iff]
  constructor
  · by_cases g : j ∈ a.q.order.paths ∧ j ∈ Pins.loopSupport H k ∧ Pins.weak B U r.base (labels hn hc j)
    · simp only [g]
      exact z.2.1 (by rw [Pins.governed,h.2.1];exact g)
    simp [g]
  split
  · rename_i g
    exact z.2.2 (by rw [h.1];exact ⟨g.1,Or.inr (g.2.resolve_left id)⟩)
  exact mem_univ _
end Route

end
end CoulombR3.Section3.Specification
