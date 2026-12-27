import NewtonI.Retry.Capture
import NewtonI.Retry.Ranks
import CoulombR3.Section3.SpeedSeen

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

def Pattern (P : Trial A) (t : Pass bg h₀ H) (graph : SimpleGraph t.J.verts) :=
  ∀ i j : t.J.verts, t.q.tree.Adj i.val j.val →
    (graph.Adj i j ↔ threshold P.N < P.eventW s(code t i,code t j))

def Same (P : Trial A) (t : Pass bg h₀ H) (graph : SimpleGraph t.J.verts) :=
  Pattern P t graph ∧ ∀ i j : t.J.verts, graph.Adj i j → t.q.tree.Adj i.val j.val

lemma same_marks (m : Marks P t.turn marks) : Same P t (shrink t.J marks) := by
  constructor
  · intro i j a
    rw [P.event_pair (show code t i ≠ code t j from fun e => a.ne (Subtype.ext e))]
    exact m.test a
  exact fun i j a => flags_le marks a

lemma same_eq (k : Same P t graph) (m : Marks P t.turn marks) : graph = shrink t.J marks := by
  have z := same_marks m
  ext i j
  by_cases b : t.q.tree.Adj i.val j.val
  · exact (k.1 _ _ b).trans (z.1 _ _ b).symm
  exact iff_of_false (fun h => b (k.2 i j h)) (fun h => b (z.2 i j h))

def sign (P : Trial A) (t : Pass bg h₀ H) (g : SimpleGraph t.J.verts) (u v : t.J.verts) :=
  t.cut = none ∧ Same P t g ∧
    ∃ e, s(code t u,code t v) = key e ∧ P.N^(-(1/1000:ℝ)) ≤ P.G.R e

lemma signB (b : Stop.Known X (qChoice bg err h₀) σ) (t : Pass bg h₀ H)
    (g : SimpleGraph t.J.verts) (u v : t.J.verts) :
    Known fun y => sign (X y) t g u v := by
  refine (Known.const _).both ((Known.both ?_ (Known.const _)).both ?_)
  · apply Known.bits (fun x e => threshold (X x).N < (X x).eventW e)
    · exact fun e => Known.lt (measurable_const (a:=threshold (A.n:ℝ))) (b.labelW e)
    intro x y h p i j m
    exact (p i j m).trans (h _)
  exact Known.some (fun e => (Known.const _).both
    (Known.le (measurable_const (a:=(A.n:ℝ)^(-(1/1000:ℝ)))) (b.spread e)))

def litAll (P : Trial A) (t : Pass bg h₀ H) :=
  t.cut = none ∧ ∀ i ∈ (subgraph t).edgeSet, P.N^(-alpha0) ≤ P.eventW i

lemma litB (b : Stop.Known X (qChoice bg err h₀) σ) (t : Pass bg h₀ H) :
    Known fun y => litAll (X y) t :=
  (Known.const _).both (Known.each fun i _ =>
    Known.le (measurable_const (a:=(A.n:ℝ)^(-alpha0))) (b.labelW i))

lemma all_of_loss (c : t.cut = none)
    (l : Reduction.loss P.N P.eventW (subgraph t) ≤ toll bg) : litAll P t :=
  ⟨c,fun _ h => VelocityTest.loss_floor P.G.N_one _ P.event_pos (l.trans (toll_small _)) h⟩


end
end NewtonI.Retry
