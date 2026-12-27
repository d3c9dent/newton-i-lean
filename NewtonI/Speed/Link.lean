import NewtonI.Speed.Observe

open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal Sym2
namespace NewtonI.Speed
open CoulombR3.Section1 CoulombR3.Section2 SimpleGraph CoulombR3.Section3
open NewtonI.Particles Physical Physical.Trial Timing
noncomputable section
set_option maxHeartbeats 1650000
set_option synthInstance.maxHeartbeats 110000
set_option maxRecDepth 5000
set_option synthInstance.maxSize 8192
open CoulombR3.Section3.Coordinates NewtonI.Coordinates Physical.PinLedger Physical.SyncPin
open CoulombR3.Section3.Coordinates.Range
open CoulombR3.Section2.Sync Reduction Reduction.Blocks Replay TreeVolume NewtonI.Tree FirstEquality
attribute [local instance high] Replay.liveEq
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine Sync.size
variable {A : Cover.Family} {P Q : Trial A} {bg : Physical.Background}
  {err C₀ a C D G c B : ℝ} {h₀ : 0 < err} {ch : FixedChoice bg err h₀}
  {n k Mp g : ℕ} {H : Full A.n} {p : PinLedger.Plan H} {q : Branch H}
   {t₀ : H.verts → ℝ}
   {o : Orientation q} {use : Set (Ed q)}
open Pair hiding power
open Weights Passage NewtonI.Plain
open scoped NewtonI.Descent
variable {e : Edge A.n} {i : Ed q}
  {X : Sample A.n → Trial A} {E : Set (Sample A.n)} {δ : ℝ} {σ : Arc.Parameters}
open NewtonI.Seed

variable {I J : Full A.n} {t : Pass bg h₀ H} {d : Badge A t}
variable {v₁ : TreeVolume.Times t.q} {e₁ : Sym2 t.J.verts}
open Specification (Route delta extra inverseTree inflate)
variable {y : Sample A.n} {U : Set (Pins.Times A.n)}
variable {r : Bid A t.q} {tm : Timer t}
variable {Z : Set (TreeVolume.Config (Ed t.q))} {z : TreeVolume.Config (Ed t.q)}
open Coarse
open FirstEquality (power)
open Specification (focus Core focus_meas slicePins combine project_combine PinsOut PinsIn extendIn)
variable {F : NewtonBackground} {J₀ : ℝ≥0∞}

open VelocityTest (keptSet Two upEdge downEdge imageEdge sub_product)
variable {e₀ f : PairId A.n} {M x ζ ρ h : ℝ}
open VelocityTest (code code_mem place)
variable {i₀ i₁ : Fin A.n} {r₀ s W : ℝ}
variable {P₁ : Trial A} {z' : TreeVolume.Config (Ed t.q)}
  {u v y₁ : t.J.verts}
open Specification (twig)
variable {b b' : t.J.verts → RoughPin} {z₀ : PhasePoint}

structure Linked (P Q : Trial A) (W : ℝ) (tm : Timer t)
    (b b' : t.J.verts → RoughPin) (z₀ : PhasePoint) : Prop where
  matchA : Physical.Matches bg A A.n
  nn : 0 ≤ W
  driftP : Drift P (subgraph t) W
  driftQ : Drift Q (subgraph t) W
  viewP : Observed P W tm b z₀
  viewQ : Observed Q W tm b' z₀
  times : ∀ x, (b x).1 = (b' x).1

def mismatch (P Q : Trial A) (t : Pass bg h₀ H) (y : t.J.verts) (s : ℝ) :=
  ‖P.P.z s (code t y) - Q.P.z s (code t y)‖
def axle (bg : Background) := (2+2*bg.M)*4

lemma axle_nn (bg : Background) : 0 ≤ axle bg := by unfold axle;linarith only [bg.hM]

variable (l : Linked P Q W tm b b' z₀)
include l

lemma Linked.sync (h : 0 < height t u) : max (b u).1 0 ∈ P.commonSet Q :=
  common (l.viewP.time _ h) (by rw [l.times]; exact l.viewQ.time _ h)

lemma Linked.segments (h : 0 < height t u) (eq : b u = b' u) :
    ‖Restore.segment P (code t u) (code t (prev t u h)) (b u).1 -
     Restore.segment Q (code t u) (code t (prev t u h)) (b u).1‖ ≤ 4*W := by
  have j := l.viewQ.pin _ h
  rw [←eq] at j
  refine (norm_sub_le_norm_sub_add_norm_sub _ (b u).2 _).trans ?_
  rw [norm_sub_rev _ (b u).2]
  exact (add_le_add (l.viewP.pin _ h) j).trans_eq (by ring)

lemma Linked.enter (h : 0 < height t u) (eq : b u = b' u) :
    mismatch P Q t u (max (b u).1 0) ≤ mismatch P Q t (prev t u h) (max (b u).1 0) + axle bg * W := by
  let s := max (b u).1 0
  let x := P.P.z s (code t u) - P.P.z s (code t (prev t u h))
  let y := Q.P.z s (code t u) - Q.P.z s (code t (prev t u h))
  have a : ‖x-y‖ ≤ axle bg * W := by
    rw [Prod.norm_def]
    refine (max_le_add_of_nonneg (norm_nonneg _) (norm_nonneg _)).trans
      ((Restore.backwards (A:=A) (l.viewP.back _ h) x y).trans ?_)
    rw [axle,mul_assoc,←l.matchA.2.2.2.1]
    exact mul_le_mul_of_nonneg_left (l.segments h eq) (by linarith only [A.mass])
  unfold x y at a
  rw [sub_sub_sub_comm] at a
  rw [add_comm]
  exact (norm_le_norm_sub_add _ _).trans (add_le_add a le_rfl)

lemma Linked.go (hs : s ∈ P.commonSet Q) (hr : r₀ ∈ P.commonSet Q) :
    mismatch P Q t u r₀ ≤ amp bg * (2*mismatch P Q t u s + 8*W) :=
  shift l.matchA l.driftP l.driftQ l.nn (code_mem t u) (code_mem t u) hs hr


end
end NewtonI.Speed

