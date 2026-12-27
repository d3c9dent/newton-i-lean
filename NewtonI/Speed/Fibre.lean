import NewtonI.Speed.Diameter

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
open Specification (replant_at)
variable {S : Set (Inside t)} {j : Core t.q t.J}

lemma pin_zero (t : Pass bg h₀ H) (z : TreeVolume.Config (Ed t.q)) :
    pins t z t.entry = 0 :=
  (replant_at (root:=t.entry) t.held t.away z.1 t.entry).trans
    (plant_zero t.tree t.away z.1)

lemma pin_place (t : Pass bg h₀ H) (z : TreeVolume.Config (Ed t.q)) (j : Core t.q t.J) :
    pins t z (place t j).val = (focus t.J z).1 j :=
  (replant_at (root:=t.entry) t.held t.away z.1 (place t j).val).trans
    (plant_at t.tree t.away z.1 j.val)

lemma recorded (t : Pass bg h₀ H) (u : t.J.verts) (h : u ≠ t.entry) :
    ∃ j, (place t j).val = u :=
  ⟨(place t).symm ⟨u,h⟩,congrArg Subtype.val ((place t).apply_symm_apply _)⟩

structure Record (W : ℝ) (tm : Timer t) (u v : t.J.verts)
    (P : Trial A) (z : TreeVolume.Config (Ed t.q)) : Prop where
  field : Drift P (subgraph t) W
  view : Observed P W tm (pins t z) z.2
  meet : Meet P W (code t u) (code t v)

def Admits (A : Cover.Family) {H : Full A.n} {t : Pass bg h₀ H}
    (W : ℝ) (tm : Timer t) (u v : t.J.verts) (S : Set (Inside t)) :=
  ∀ y ∈ S, ∃ P z, Record W tm u v P z ∧ focus t.J z = y

lemma fibre_diameter (m : Physical.Matches bg A A.n) (p : 0 ≤ W)
    (size : (subgraph t).edgeSet.ncard ≤ seedLimit bg)
    (dp : height t u ≤ height t v) (ne : u ≠ v)
    (slot : (place t j).val = v) (h : Admits A W tm u v S)
    (g : Core t.q t.J → RoughPin) (z₁ : PhasePoint) (s : ℝ) (r w w' : R3)
    (i : (update g j (s,r,w),z₁) ∈ S) (i' : (update g j (s,r,w'),z₁) ∈ S) :
    ‖w-w'‖ ≤ diamCost bg * W := by
  obtain ⟨P,z,a,e⟩ := h _ i
  obtain ⟨Q,z',a',e'⟩ := h _ i'
  have i₁ : pins t z v = (s,r,w) := by rw [←slot,pin_place,e];exact update_self ..
  have i₂ : pins t z' v = (s,r,w') := by rw [←slot,pin_place,e']; exact update_self ..
  have f (y) (k : y ≠ v) : pins t z y = pins t z' y := by
    by_cases eq : y = t.entry
    · rw [eq,pin_zero,pin_zero]
    obtain ⟨l,rfl⟩ := recorded t y eq
    have d : l ≠ j := by rintro rfl; exact k slot
    rw [pin_place,pin_place,e,e']
    simp only [update_of_ne d]
  have link : Linked P Q W tm (pins t z) (pins t z') z₁ := by
    refine ⟨m,p,a.field,a'.field,?_,?_,?_⟩
    · rw [←(show z.2 = z₁ from congrArg Prod.snd e)];exact a.view
    · rw [←(show z'.2 = z₁ from congrArg Prod.snd e')];exact a'.view
    intro x
    by_cases c : x = v
    · rw [c,i₁,i₂]
    rw [f _ c]
  have t₁ := link.diameter size f ne dp a.meet a'.meet
  rw [i₁,i₂] at t₁
  exact t₁


end
end NewtonI.Speed

