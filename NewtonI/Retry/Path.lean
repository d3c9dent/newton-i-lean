import NewtonI.Retry.Review

open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal Sym2
namespace NewtonI.Retry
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
open NewtonI.Speed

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
open Specification (replant_at)
variable {S : Set (Inside t)} {j : Core t.q t.J}
open NewtonI.Tree.PriceData
open VelocityTest (many)
variable {K : ℝ≥0∞}
open Specification (insideCost)
variable {test : Trial A → Prop} {b₀ : Stop.Known X (qChoice bg err h₀) σ}
variable {menu : Menu A bg h₀ k}
variable {f₁ : Edge A.n} {R : ℝ}
variable {j₀ : ℕ}
open Specification (closed shrink twig_dist twig_parent twig_child shrink_matches)
variable {L : RoughSpatialField} {kit : Kit} {graph : SimpleGraph t.J.verts}
  {data : RoughFieldData kit.Tbar kit.T} {marks : Finset (Ed t.q)}

def lag (N : ℝ) := N ^ (-(3/100:ℝ))
def step (N : ℝ) := 4 * TreeVolume.allowance N

def path (kit : Kit) (L : RoughSpatialField) (tm : Timer t) (g : SimpleGraph t.J.verts)
    (p : t.J.verts → RoughPin) (z : PhasePoint) :=
  roughOrbit (twig t.q t.J) t.twigs t.entry L (drive kit t.twigs t.entry g) kit.zero
    (fun _ => restart kit L (drive kit t.twigs t.entry g p) t.entry (epoch tm p) z) p

structure Again (kit : Kit) (L : RoughSpatialField) (tm : Timer t) (g : SimpleGraph t.J.verts)
    (u v : t.J.verts) (p : t.J.verts → RoughPin) (z : PhasePoint) : Prop where
  speed : ∀ y, ∀ s ∈ kit.interval, ‖(path kit L tm g p z y s).2‖ ≤ kit.C
  touch : ∃ s ∈ kit.interval, lag A.n ≤ |s - (p u).1| ∧
    ‖(path kit L tm g p z u s).1 - (path kit L tm g p z v s).1‖ ≤ step A.n

def Meets (kit : Kit) (L : RoughSpatialField) (tm : Timer t) (g : SimpleGraph t.J.verts)
    (u v : t.J.verts) (S : Set (Inside t)) :=
  ∀ y ∈ S, ∃ z, Again kit L tm g u v (pins t z) z.2 ∧ focus t.J z = y

lemma path_eq (m : TreeVolume.Matches (flags marks))
    (cl : closed t.J marks) (hs : dial tm z.1 ∈ kit.interval) (y : t.J.verts) (s : ℝ) :
    path kit L tm (shrink t.J marks) (pins t z) z.2 y s =
    roughOrbit t.q.tree t.tree t.origin L (pulses kit t.tree t.origin marks)
      kit.zero (fun _ => reset kit t.tree t.origin marks L (plant t.tree t.away z.1) hs z.2)
        (plant t.tree t.away z.1) y.val s := by
  have u : ∀ y : t.J.verts, pins t z y = plant t.tree t.away z.1 y.val :=
    replant_at (root:=t.entry) t.held t.away z.1
  unfold path
  rw [epoch_eq,restart_pin (tree:=t.tree) L cl m u hs]
  exact twig_orbit (root:=t.entry) (tree:=t.tree) (sub:=t.twigs) cl m u y s


end
end NewtonI.Retry
