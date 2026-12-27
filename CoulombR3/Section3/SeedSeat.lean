import CoulombR3.Section3.SeedAdmissible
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

structure Seat (a : Route r H) where
  u : TreeVolume.Times a.q → H.verts → ℝ
  use : Set (Ed a.q)
  meas : Measurable u
  loc : TimeLocal a.J u a.origin
  onJ : LocalUse a.J use

namespace Seat
variable (p₁ : Seat a)
def zero (a : Route r H) : Seat a :=
  ⟨fun _ _ => 0,∅,measurable_const,zero_local,fun _ m => (Set.notMem_empty _ m).elim⟩

def Roots (P : GroupSystem n) (v : TreeVolume.Times a.q) :=
  ∀ j, a.q.order.z j = j → p₁.u v j ∈ Icc 0 P.t₁
def Fitting (v : TreeVolume.Times a.q) :=
  Fits a.turn p₁.use v (scene a.q a.i v (p₁.u v) a.F a.S)

def Lives (B : ExtendedBackground) (U : Pins.Calibration) (bM d Z A : ℝ)
    (k b : ℕ) (hn : 3 ≤ n) (hc : P.cls = fun _ => 0) (t : Pins.Times n) :=
  Admissible r B U bM d A k a.i t a.q.order.paths H (labels hn hc) ∧
  Pins.Tracks H B.T t (r.variation Z k b) ∧
  ExteriorCheck a.J B A d P a.q (project a.q t) ∧
  p₁.Roots P (project a.q t) ∧ p₁.Fitting (project a.q t)

lemma roots_known {X : Type} [MeasurableSpace X] {Q : X → GroupSystem n}
    (h : Measurable fun x => (Q x).t₁) {w : X → TreeVolume.Times a.q} (m : Measurable w) :
    Known fun x => p₁.Roots (Q x) (w x) := by
  refine Known.each fun j _ => ?_
  have z := (measurable_pi_apply j).comp (p₁.meas.comp m)
  exact (Known.le measurable_const z).both (Known.le z h)

lemma fit_meas : Known p₁.Fitting := by
  refine Known.each fun e _ => ?_
  have h : Measurable fun v : TreeVolume.Times a.q => pin (v e) := (measurable_pi_apply e).max measurable_const
  exact (Known.const _).imp (Known.eq (anchor_meas p₁.meas _) h)

def space (O : Observation r B A D₀ Z M₀ n) (U : Pins.Calibration) (bM d ε b₀ η : ℝ)
    (k b : ℕ) : Set (State n × Pins.Times n) :=
  O.included '' {z | AdmissibleRoute r B U A ε D₀ Z b₀ η k a O.hn (O.hc z.1) ∧
    p₁.Lives B U bM d Z A k b O.hn (O.hc z.1) z.2}

lemma space_meas (O : Observation r B A D₀ Z M₀ n) (tab : Tables r B U A d bM n)
    (ε b₀ η : ℝ) (k b : ℕ) : MeasurableSet (p₁.space O U bM d ε b₀ η k b) := by
  apply ((MeasurableEmbedding.subtypeVal O.m).prodMap MeasurableEmbedding.id).measurableSet_image'
  let Q := fun z : O.S × Pins.Times n => O.P z.1
  have s : Surveyed B U r A d bM Q := (O.surveyed tab).along Prod.fst measurable_fst
  have m : Measurable (fun z : O.S × Pins.Times n => project a.q z.2) :=
    (project_meas a.q).comp measurable_snd
  have z : Known fun x : O.S × Pins.Times n => Pins.Tracks H B.T x.2 (r.variation Z k b) :=
    (Pins.tracks_closed H B.T _).measurableSet.preimage measurable_snd
  exact ((recorded O tab a ε b₀ η k).comp measurable_fst).both
    ((clocks_known (P:=Q) (hn:=O.hn) (c:=fun z => O.hc z.1) s a k measurable_snd).both
    (z.both ((checked_known s O.hn (fun z => O.hc z.1) a measurable_snd).both
    ((p₁.roots_known s.stop m).both (p₁.fit_meas.comp m)))))
end Seat

end
end CoulombR3.Section3.Specification
