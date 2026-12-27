import NewtonI.Seed.Cost
import CoulombR3.Section3.PlainCompact

open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal Sym2
namespace NewtonI.Seed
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
  {l : List (Replay.Move H.verts)} {t₀ : H.verts → ℝ}
  {v : TreeVolume.Times q} {o : Orientation q} {use : Set (Ed q)}
open Pair hiding power
open Weights Passage NewtonI.Plain
open scoped NewtonI.Descent
variable {e : Edge A.n} {i : Ed q}
  {X : Sample A.n → Trial A} {E : Set (Sample A.n)} {δ : ℝ} {σ : Arc.Parameters}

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


def Realized (X : Sample A.n → Trial A) (ch : FixedChoice bg err h₀)
    (Mp : ℕ) (C₀ C a : ℝ) (t : Pass bg h₀ H) (d : Badge A t)
    (r : Bid A t.q) (tm : Timer t) (y : Inside t) :=
  ∃ P z, X P.P.x = P ∧ Picture P ch Mp C₀ C a t d r tm z ∧ focus t.J z = y

def PricedOn (X : Sample A.n → Trial A) (ch : FixedChoice bg err h₀)
    (Mp : ℕ) (C₀ C a : ℝ) (t : Pass bg h₀ H) (d : Badge A t) (r : Bid A t.q) :=
  ∃ (tm : Timer t) (L : Inside t → ℝ≥0∞), Measurable L ∧ Major ch Mp C₀ C a t d r tm L ∧
    ∀ Q v, Window Q ch Mp t d v → Stop.Usable Q ch C₀ C →
      Coarse.PriceReady Q ch Mp C₀ (decode t) t.q.order.moves t.q ∅ (tags t) a →
      ∀ S, MeasurableSet S → (∀ y ∈ S, Realized X ch Mp C₀ C a t d r tm y) →
        localCost Q ch a t (S.indicator L) ≤ power A.n (target t)

lemma Priced.on (h : Priced ch Mp C₀ C a t d r) : PricedOn X ch Mp C₀ C a t d r := by
  obtain ⟨tm,L,m,v,b⟩ := h
  exact ⟨tm,L,m,v,fun Q v w u p S _ _ =>
    (lintegral_mono (fun y => (show S.indicator L y ≤ L y by by_cases m : y ∈ S <;> simp [m]))).trans (b Q v w u p)⟩

lemma Model.visible (u : Model ch Mp C₀ C a t d r tm Q Z)
    (L : Inside t → ℝ≥0∞) :
    ∃ S, MeasurableSet S ∧ S ⊆ focus t.J '' Z ∧
      integrate (Tree.laws (fees Q ch a t)) (Z.indicator (clip t L ∘ focus t.J)) =
        integrate (Tree.laws (fees Q ch a t)) (Z.indicator (clip t (S.indicator L) ∘ focus t.J)) := by
  have := u.finite
  have : BorelSpace PhasePoint := Prod.borelSpace
  have : BorelSpace RoughPin := Prod.borelSpace
  have : BorelSpace (Ed t.q → RoughPin) := Pi.borelSpace
  have : BorelSpace (Core t.q t.J → RoughPin) := Pi.borelSpace
  have : BorelSpace (TreeVolume.Config (Ed t.q)) := Prod.borelSpace
  have : BorelSpace (Inside t) := Prod.borelSpace
  obtain ⟨S,m,i,h⟩ := project_core ((Measure.pi (Tree.laws (fees Q ch a t))).prod volume)
    u.meas (show Measurable (focus t.J) from focus_meas)
  refine ⟨S,m,i,lintegral_congr_ae ?_⟩
  filter_upwards [h] with z hz
  by_cases e : z ∈ Z
  · simp only [indicator_of_mem e,comp_apply,clip,indicator_of_mem (hz e)]
  simp only [indicator_of_notMem e]


end
end NewtonI.Seed

