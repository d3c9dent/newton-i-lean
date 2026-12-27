import NewtonI.Coarse.Forecast

open Filter Set Function MeasureTheory Metric SimpleGraph
open scoped ENNReal NNReal Interval Topology Sym2 Classical
open CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section3
namespace NewtonI.Coarse
noncomputable section
set_option maxHeartbeats 2100000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 6600
set_option synthInstance.maxHeartbeats 95000
open TreeVolume CoulombR3.Section3.Coordinates CoulombR3.Section3.Coordinates.Range
open Reduction.Blocks Replay
attribute [local instance high] Replay.liveEq

open NewtonI.Particles Physical Physical.Trial
open NewtonI.Coordinates NewtonI.Tree Physical.PinLedger Physical.SyncPin Timing
open NewtonI.Tree.PriceData
variable {A : Cover.Family} {P Q : Trial A}
  {bg : Physical.Background} {err C₀ : ℝ} {h₀ : 0 < err} {ch : FixedChoice bg err h₀}
  {Mp : ℕ} {H : Full A.n} {p : PinLedger.Plan H} {q : Branch H}
  {l : List (Replay.Move H.verts)} {u : PairId A.n → ℝ} {t₀ : H.verts → ℝ}
  {x y z : H.verts} {d a s C G K : ℝ} {L : Layout H.verts}
  {v : Times q} {o : Orientation q} {use : Set (Ed q)}
  {w : FixedLabels p} {tag : Set (Ed q)} {B : Kit}
  {j : Ed q} {e : Edge A.n} {i i₀ i₁ : Fin A.n} {t : ℝ}
  {σ : Finset (Ed q)} {tree : q.tree.IsTree} {away : Away o x}
  {g : H.verts → RoughPin} {D : RoughSpatialField} {z₃ : PhasePoint}
  {a₁ b₁ y₁ y₂ : H.verts}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.fine Pins.Powers.levels Sync.size

variable {z₂ : Phases (Ed q) × PhasePoint}
  {F₁ : H.verts → ℝ → R3}
  {Y₁ : ∀ y, RoughLeg B.interval D.value (F₁ y)}
  {data : RoughFieldData B.Tbar B.T}
  {W Z : ℝ}
structure Relates (P : Trial A) (B : Kit) (bg : Physical.Background) (v : Times q) : Prop where
  guess : Guess P B bg
  center : Centered P bg v
  space : (allowance bg A.n)^4 ≤ B.C
  big : Rough.Large P.N (allowance bg A.n)

namespace View
variable (r₁ : View P ch Mp C₀ B p l q x d o v t₀ use z₂)
variable (rel : Relates P B bg v)
include r₁ rel

lemma signaled {r : RoughPin} (h : Hard P i i₀) 
    (w : Forecast P i i₀ B r ((allowance bg A.n)^4) W) :
    Source P i ((allowance bg A.n)^4) (B.U.force r) := by
  have cost := row_price r₁.setup.toEquipped r₁.matchA r₁.ready.choice rel.big
  exact live_source r₁.ready.stop cost h (fun _ h' => r₁.partner h' h)
    (fun _ h' => r₁.partner h' ((hard_swap ..).mp h)) w.accurate
    (B.U.force_int _) (fun _ h => B.U.force_negative _ h) w.total

lemma signals (tree : q.tree.IsTree) (away : Away o x)
    (h : Marks P o σ) (fit : IndexFit o v z₂ g) (y : H.verts) :
    Source P y.val ((allowance bg A.n)^4) ((pulses B tree x σ g).force y) := by
  by_cases d : ∃ z, (flags σ).Adj y z
  · obtain ⟨z,f⟩ := d
    have b := flags_le σ f
    let j : Ed q := ⟨s(y,z),b⟩
    have u : j ∈ σ := by
      obtain ⟨⟨e,m,e₁⟩,_⟩ := (fromEdgeSet_adj _).mp f
      exact (Subtype.ext e₁ : e=j) ▸ m
    have pred := r₁.forecast rel.guess rel.center rel.space ((h j).mp u)
    have s := roughIncident_signs q.tree tree x (flags σ) (fun _ => B.U.force)
      (a:=-B.Tbar) (b:=B.T) (fun _ p => (B.U.force_int p).integrableOn)
      (fun e f => (r₁.pattern h) e f) g (away.child tree j u)
    rw [fit] at s
    rcases Sym2.eq_iff.mp (show s(y,z) = s(o.child j,o.father j) from o.names j) with a|a
    · rw [a.1]
      unfold pulses
      rw [s.2]
      exact r₁.signaled rel ((h j).mp u) pred
    rw [a.1]
    unfold pulses
    rw [s.1,←turn_force]
    exact r₁.signaled rel ((hard_swap ..).mp ((h j).mp u)) pred.reverse
  have u : ¬ ∃ z, roughChild q.tree tree x (flags σ) y z := fun ⟨z,_,_,m⟩ => d ⟨z,m⟩
  have l : ¬ ∃ z, roughChild q.tree tree x (flags σ) z y := fun ⟨z,_,_,m⟩ => d ⟨z,m.symm⟩
  have cost := row_price r₁.setup.toEquipped r₁.matchA r₁.ready.choice rel.big
  simp only [pulses,roughIncident,dite_eq_right u,ite_eq_right l]
  exact zero_source r₁.ready.stop cost (by positivity)
    (fun j _ => r₁.absent h (not_exists.mp d) j)

end View

end
end NewtonI.Coarse
