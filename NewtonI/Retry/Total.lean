import NewtonI.Retry.Cost
import NewtonI.Retry.Gate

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

lemma total (sheet : Sheet Q ch Mp C₀ kit.Tbar t)
    (time : kit.T = bg.T) (eq : kit.C = Rough.cap A.n)
    (st : step A.n ≤ lag A.n) (size : (subgraph t).edgeSet.ncard ≤ seedLimit bg)
    (ms : MeasurableSet S) (inside : ∀ y ∈ S, y.2 ∈ box bg h₀ C₀ A.n)
    (o : ordinary t.twigs t.entry graph u v)
    (h : Meets kit data.field tm graph u v S) :
    localLaw Q ch kit.Tbar t S ≤ due ch kit.Tbar C₀ * power A.n (3*dg bg err/2 - 1/20) := by
  have n : 0 < (A.n:ℝ) := Q.nn
  have k (z : PhasePoint) :
      Measure.pi (law Q ch kit.Tbar t) {b | (b,z) ∈ S} ≤
        coefficient bg kit.Tbar * power A.n (-(1/20:ℝ)) * bundle ch kit.Tbar := by
    by_cases y : Speed.Clear t
    · have ne : u ≠ t.entry := by
        have g := o.choose
        intro r
        rw [r,dist_self] at g
        omega
      obtain ⟨j,s⟩ := recorded t u ne
      exact (sheet.point size ms z j (point_charge sheet time ms z st y o s h)).trans
        (mul_le_mul_left (cost_net Q.one time eq) _)
    unfold Speed.Clear at y
    push Not at y
    obtain ⟨i,pin⟩ := y
    apply sheet.point size ms z i
    intro g
    exact (measure_mono (subset_univ _)).trans
      (((sheet.slow pin).trans (power_le Q.one (by linarith only [(reserves bg).1]))).trans
       (le_mul_of_one_le_left' (le_max_left ..)))
  refine (sheet.root ms inside k).trans_eq ?_
  rw [sub_eq_add_neg,power_plus n,due]
  ac_rfl

def bid (b : Stop.Known X (qChoice bg err h₀) σ) (t : Pass bg h₀ H)
    (g : SimpleGraph t.J.verts) (u v : t.J.verts) :=
  flatBid t.q (fun P => sign P t g u v) (signB b t g u v) (purchase bg)

lemma evidence {l : Inside t}
    (y : Realized X ch Mp C₀ C a t d (bid b₀ t graph u v) tm l) :
    ∃ P z, sign P t graph u v ∧ Picture P ch Mp C₀ C a t d (bid b₀ t graph u v) tm z ∧
      focus t.J z = l := by
  obtain ⟨P,z,a,b,c⟩ := y
  exact ⟨P,z,a ▸ (show sign (X P.P.x) t graph u v from b.gate),b,c⟩


end
end NewtonI.Retry

