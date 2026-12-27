import CoulombR3.Section3.PlainRetain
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

structure Observation (r : Coordinates.Range) (B : ExtendedBackground)
    (A D Z : ℝ) (M₀ n : ℕ) where
  S : Set (State n)
  m : MeasurableSet S
  τ : State n → ℝ
  clock : Measurable τ
  P : S → GroupSystem n
  hn : 3 ≤ n
  hc : ∀ y, (P y).cls = fun _ => 0
  start : ∀ y, history (P y) 0 = y.val
  stop : ∀ y, τ y.val = (P y).t₁
  good : ∀ y, Prepared r B A D Z M₀ hn (hc y)

namespace Observation
variable (w : Observation r B A D₀ Z M₀ n)

def picked (ε : ℝ) (H : Full n) (y : w.S) :=
  H ∈ Pins.underlying (pool r B A ε D₀ Z (labels w.hn (w.hc y)))

def occurs (g : ℕ) :=
  {y : State n | ∃ z : w.S, z.val = y ∧ Equality r B A D₀ Z (labels w.hn (w.hc z)) g}

def witness (U : Pins.Calibration) (bM d ε : ℝ) (k b : ℕ) (a : Ticket r g H) :=
  {z : w.S × Pins.Times n | w.picked ε H z.1 ∧
    baseRequest a B U A k w.hn (w.hc z.1) ∧
    z.2 ∈ a.times B U A d bM Z k b w.hn (w.hc z.1)}

def included : w.S × Pins.Times n → State n × Pins.Times n :=
  Prod.map Subtype.val id

def source (U : Pins.Calibration) (bM d ε : ℝ) (k b : ℕ) (a : Ticket r g H) :=
  w.included '' w.witness U bM d ε k b a

def Recorded (U : Pins.Calibration) (bM d ε : ℝ) (k b : ℕ) :=
  ∀ {g : ℕ} {H : Full n} (a : Ticket r g H), MeasurableSet (w.witness U bM d ε k b a)

lemma source_meas (h : w.Recorded U bM d ε k b) (a : Ticket r g H) :
    MeasurableSet (w.source U bM d ε k b a) :=
  ((MeasurableEmbedding.subtypeVal w.m).prodMap MeasurableEmbedding.id).measurableSet_image' (h a)

lemma selected {y : w.S} (v : w.picked ε H y) :
    r.Selected B A ε D₀ Z H (labels w.hn (w.hc y)) := by
  obtain ⟨X,⟨_,rk,sz,extn,_,pos⟩,eq⟩ := (Pins.underlying_iff _ _).mp v
  exact ⟨(w.good y).bound,X,eq,pos,rk,sz,extn⟩

lemma accepts (a : Ticket r g H) (v : 4/(r.K:ℝ) < alpha0) (b₀ : ℝ)
    (y : State n) (t : Pins.Times n) (m : (y,t) ∈ w.source U bM d ε k b a) :
    a.accepts B U bM ε d Z D₀ A b₀ k b M₀ w.τ y t := by
  obtain ⟨⟨z,t'⟩,⟨g,s,u⟩,l⟩ := m
  change (z.val,t') = (y,t) at l
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj l
  exact ⟨w.P z,w.hn,w.hc z,w.start z,w.stop z,
    (compatible_iff (w.good z) (w.selected g)).mpr s,pool_visible v g,(w.good z).fan,u⟩

lemma full {y : w.S} (v : w.picked ε H y)
    (u : a.Compatible B U A ε D₀ Z b₀ k w.hn (w.hc y)) (d bM : ℝ) (b : ℕ) :
    a.times B U A d bM Z k b w.hn (w.hc y) ⊆
      Prod.mk y.val ⁻¹' w.source U bM d ε k b a :=
  fun t m => ⟨(y,t),⟨v,(compatible_iff (w.good y) (w.selected v)).mp u,m⟩,rfl⟩
end Observation

end
end CoulombR3.Section3.FirstEquality
