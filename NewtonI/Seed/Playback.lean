import NewtonI.Seed.Cancel
import NewtonI.Coordinates.Playback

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
variable {e f : Edge A.n} {z : Sym2 (Fin A.n)} {i : Ed q}
  {X : Sample A.n → Trial A} {E : Set (Sample A.n)} {δ : ℝ} {σ : Arc.Parameters}

variable {I J D₀ : Full A.n} {L : LocalTestParams} {u₀ : ℝ → Prop}
  {X₀ : Chart A} {j : ℕ} {b η δ : ℝ}
variable {r : ℕ} {M : SimpleGraph H.verts} {L₀ : List (Sym2 H.verts)}
    {V : H.coe.Subgraph} {x : V.verts} {cut : Option (Sym2 V.verts)}
    {ρ : H.verts → H.verts}
open NewtonI.Forest

variable {X₁ K : List (Sym2 H.verts)} {Y : List (Sym2 V.verts)}
    {zi : V.verts → V.verts} {T : Finset (Sym2 H.verts)}
    {π : CoulombR3.Section3.Coordinates.Plan H.verts}
open CoulombR3.Section3.Coordinates.Tree

variable {t : Pass bg h₀ H} {D₁ : ℝ} {y : J.verts}
open Specification (Route delta extra inverseTree inflate)

variable {v₁ : TreeVolume.Times t.q} {e₁ : Sym2 t.J.verts}

/-- The additional condition on the prescribed deletion in Newton-I (prescribedD). -/
def Soft (P : Trial A) (t : Pass bg h₀ H) :=
  ∀ e, t.cut = some e →
    P.G.star (P.label (embedEdge H (embedEdge t.J e))) ≤ P.N^(-(pinParam bg t.i).a/2)

lemma none_soft (m : t.cut = none) : Soft P t :=
  fun _ h => by rw [m] at h;contradiction

lemma cover (t : Pass bg h₀ H) (m : t.q.order.π.middle = none) :
    covered t.q.order.moves = (decode t).L.toFinset := by
  change _ = t.q.deleted.toFinset
  rw [← t.eq,Order.moves,covered_append,CoulombR3.Section3.Coordinates.Plan.omitted,
    CoulombR3.Section3.Coordinates.Plan.core,m]
  simp

lemma Agrees.play (u : Agrees P t) (b : PrefixOK P ch C₀) (s : Soft P t) :
    Playback P bg (decode t) t.q.order.moves := by
  have a := u.1
  have len : t.q.order.moves.length = t.q.order.π.count := List.length_append
  have eq : (decode t).L.toFinset = t.q.order.π.middle.toFinset ∪ covered t.q.order.moves := by
    rw [← a.eq,Order.moves,covered_append,CoulombR3.Section3.Coordinates.Plan.omitted,
      CoulombR3.Section3.Coordinates.Plan.core,Finset.union_left_comm]
  refine ⟨a.valid,?_,len.le.trans a.short,by rw [eq];exact Finset.subset_union_right,?_⟩
  · have v := a.written.full
    unfold Order.blank at v
    rw [a.frame.forest,a.frame.pair,a.frame.root] at v
    rw [len]
    exact v
  intro e m n
  have v := List.mem_toFinset.mpr m
  rw [eq] at v
  have mid := Option.mem_toFinset.mp ((Finset.mem_union.mp v).resolve_right n)
  have z := (u.light b mid).trans (Real.rpow_le_rpow_of_exponent_le P.one (rate_band bg t.cut).2)
  have y := mid
  rw [a.mid] at y
  obtain ⟨i,h,rfl⟩ := Option.map_eq_some_iff.mp y
  exact ⟨by rw [eq,mid];simp,(a.ask i h).2,z,s i h⟩

lemma atRate (t : Pass bg h₀ H) :
    AtRate bg (decode t) t.q.order.moves (rate bg t.cut) := by
  by_cases h : t.q.order.π.middle = none
  · exact .inl (cover t h)
  right
  have g : t.cut ≠ none := fun e => h (by rw [t.middle,e];rfl)
  simp [rate,Option.isSome_iff_ne_none.mpr g]

end
end NewtonI.Seed
