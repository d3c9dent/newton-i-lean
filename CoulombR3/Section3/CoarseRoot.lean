import CoulombR3.Section3.CoarseSolo
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace CoulombR3.Section3.TreeVolume
open Section1 Section2 Section2.Particles Diagonal Orbit Coordinates
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {n : ℕ}


open SimpleGraph Sync PinMoment Repeat Pins.Powers
variable {P Q : GroupSystem n} {T : Twin P Q} {H : Full n} {B : ExtendedBackground}
  {U : Pins.Calibration} {A M d Z D Y C v : ℝ} {k i j b : ℕ} {t : Pins.Times n}
  {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {hc' : Q.cls = fun _ => 0}
  {w : Coordinates.Range} {ε : ℝ}
attribute [local irreducible] wide levels fine size

open Replay Reduction.Blocks Coordinates.Range Restoration
variable {q q' : Branch H} {m m' : Mode H} {b₀ η : ℝ}
    {t₀ : H.verts → ℝ} {F₀ : Set (Sym2 (Fin n))} {S₀ : Set (Sym2 H.verts)}
    {x y z : H.verts}

open Kick
variable {o : Orientation q} {v : Times q} {use : Set (Ed q)} {cp : 1 ≤ C}

variable {σ : Finset (Ed q)} {tree : q.tree.IsTree} {away : Away o x}
    {p : H.verts → RoughPin} {L : RoughSpatialField} {z₃ : PhasePoint}

variable {a₁ b₁ y₁ y₂ : H.verts}
open Section2.Reduction

variable {J₁ : Board q x} {ask short : H.verts → H.verts → Prop}
  {data : RoughFieldData B.Tbar B.T}

variable {μ : H.verts → Measure RoughPin} {ν : Ed q → Measure RoughPin}
    {M₀ r₀ : ℕ} {free : H.verts → Prop}

lemma reset_mp (tree : q.tree.IsTree) (x : H.verts) (σ : Finset (Ed q))
    (data : RoughFieldData B.Tbar B.T) (p : H.verts → RoughPin) {s : ℝ}
    (hs : s ∈ Kick.span B) :
    MeasurePreserving (reset B tree x σ data.field p hs) volume volume := by
  apply data.field.flow_measurePreserving hs (Kick.zero B) ((running B tree x σ p).integrable x)
  intro t _ z u v
  by_cases h : t ∈ Icc 0 B.T
  · simpa [RoughFieldData.field,RoughFieldData.extend,h] using data.sym t h z u v
  simp [RoughFieldData.field,RoughFieldData.extend,h]

def volume39 (w : Coordinates.Range) (B : ExtendedBackground) (C : ℝ) :=
  volume (Metric.closedBall (0 : PhasePoint) (budget w B C))

lemma volume39_lt (w : Coordinates.Range) (B : ExtendedBackground) (C : ℝ) :
    volume39 w B C < ⊤ := (isCompact_closedBall _ _).measure_lt_top

namespace Board
variable (j : Board q x)
def sheets (w : Coordinates.Range) (B : ExtendedBackground) (C : ℝ)
    (L : RoughSpatialField) :=
  {p : Tape H | p.1 ∈ j.event w B C L p.2}

lemma at_zero (h : p ∈ j.event w B C L z₃) :
    z₃ ∈ Metric.closedBall (0 : PhasePoint) (budget w B C) := by
  have e := root_at_zero B j.tree x j.marks L z₃ p
  rw [legs_zero] at e
  exact e ▸ (h.1 x).2.1

lemma integrate [∀ y, IsFiniteMeasure (μ y)] {r : ℕ}
    (bound : ∀ z, Measure.pi μ (j.event w B C L z) ≤ cost39 w B A q r) :
    ((Measure.pi μ).prod volume) (j.sheets w B C L) ≤
      volume39 w B C * cost39 w B A q r := by
  let ball := Metric.closedBall (0 : PhasePoint) (budget w B C)
  have m : MeasurableSet ball := measurableSet_closedBall
  rw [sheets,Measure.prod_apply_symm (j.joint w B C L)]
  calc
    _ ≤ ∫⁻ z, ball.indicator (fun _ => cost39 w B A q r) z ∂volume := by
      refine lintegral_mono fun z => ?_
      change Measure.pi μ (j.event w B C L z) ≤ _
      by_cases h : z ∈ ball
      · rw [indicator_of_mem h]
        exact bound z
      have e : j.event w B C L z = ∅ :=
        Set.eq_empty_of_forall_notMem fun _ u => h (j.at_zero u)
      rw [e,measure_empty]; exact bot_le
    _ = _ := by rw [lintegral_indicator m,setLIntegral_const,mul_comm]; rfl
end Board

end
end CoulombR3.Section3.TreeVolume
