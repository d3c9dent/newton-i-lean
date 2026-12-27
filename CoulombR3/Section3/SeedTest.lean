import CoulombR3.Section3.SeedTariff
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

variable {p₁ : Seat a} {G₀ : Config (Core a.q a.J) → ℝ≥0∞}
    {b₃ : ℕ} {R' : Set (State n × TreeVolume.Times a.q)}

variable {θ : ℝ} {D₁ : ℝ≥0∞} {r₁ : ℕ}
attribute [local irreducible] Coordinates.Range.g

structure Test (a : Route r H) where
  seat : Seat a
  majorant : Config (Core a.q a.J) → ℝ≥0∞
  measurable : Measurable majorant

namespace Test
variable (p₂ : Test a)
def Costs (B : ExtendedBackground) (U : Pins.Calibration) (A θ : ℝ) :=
  localCost r B U A a.q a.J a.ξ a.cut a.F p₂.seat.use p₂.majorant ≤ a.target θ

def Handles (O : Observation r B A D₀ Z M₀ n) (U : Pins.Calibration)
    (bM d ε b₀ η : ℝ) (k b : ℕ) (z : O.S) (t : Pins.Request n) (b₂ : ℝ≥0∞) :=
  AdmissibleRoute r B U A ε D₀ Z b₀ η k a O.hn (O.hc z) ∧
  Heavy r B A O.hn (O.hc z) (a.J.map H.hom) ∧
  a.Legal B U A k b O.hn (O.hc z) t ∧
  p₂.seat.Transfer B U bM d Z A k (b+1) O.hn (O.hc z)
    (a.useTimes B U A d bM Z k b O.hn (O.hc z) t) b₂ p₂.majorant

def Pays (O : Observation r B A D₀ Z M₀ n) (U : Pins.Calibration)
    (bM d ε b₀ η : ℝ) (k b : ℕ) (y : State n) (c : ℝ≥0∞) :=
  ∀ z : O.S, z.val = y → ∀ t b₂, p₂.Handles O U bM d ε b₀ η k b z t b₂ →
    contribution r B A ε O.hn (O.hc z) (a.J.map H.hom) H
      (a.useTimes B U A d bM Z k b O.hn (O.hc z) t) b₂ ≤ c
end Test

namespace Route
def initial (a : Route r H) (O : Observation r B A D₀ Z M₀ n)
    (U : Pins.Calibration) (bM d ε b₀ η : ℝ) (k b : ℕ) :=
  O.included '' {z | AdmissibleRoute r B U A ε D₀ Z b₀ η k a O.hn (O.hc z.1) ∧
    z.2 ∈ a.useTimes B U A d bM Z k b O.hn (O.hc z.1) a.free}

lemma initial_meas (a : Route r H) (O : Observation r B A D₀ Z M₀ n)
    (tab : Tables r B U A d bM n) (ε b₀ η : ℝ) (k b : ℕ) :
    MeasurableSet (a.initial O U bM d ε b₀ η k b) := by
  apply ((MeasurableEmbedding.subtypeVal O.m).prodMap MeasurableEmbedding.id).measurableSet_image'
  have m : Known fun z : O.S × Pins.Times n =>
      z.2 ∈ a.useTimes B U A d bM Z k b O.hn (O.hc z.1) a.free :=
    ((O.surveyed tab).along Prod.fst measurable_fst).eligibleB (c:=fun z => O.hc z.1) (hn:=O.hn)
      H measurable_snd Z k b a.free (fun _ _ _ => MeasurableSet.univ)
  exact ((recorded O tab a ε b₀ η k).comp measurable_fst).both m

lemma for_blocks (ap : 0 < A) (p : 3 ≤ (n:ℝ))
    (sub : R' ⊆ forget a.q '' a.initial O U bM d ε b₀ η k b) :
    Admits r B U bM ε d Z D₀ A b₀ k (b+1) a.i a.q a.mode a.turn ∅ (fun _ _ => 0)
      a.F a.S O.τ R' (fun _ => TimedAt B p (massCap r Z k b) a.q) := by
  intro y v m
  obtain ⟨_,⟨⟨z,t⟩,⟨h,l⟩,rfl⟩,eq⟩ := sub m
  change (z.val,project a.q t) = (y,v) at eq
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
  have f := h.compatible ap (O.good z)
  have u := Seat.original f l (Nat.le_succ b)
  exact ⟨_,O.start z,O.stop z,u.realizes f,u.2.2.2.2,tags_original p f.2.1 l⟩
end Route

end
end CoulombR3.Section3.Specification
