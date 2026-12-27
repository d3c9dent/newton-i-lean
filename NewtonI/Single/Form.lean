import NewtonI.Single.Wide
import NewtonI.Single.Section

open Filter Set Function MeasureTheory Metric SimpleGraph
open scoped ENNReal NNReal Interval Topology Sym2 Classical
open CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section3
namespace NewtonI.Coarse.Single
noncomputable section
set_option maxHeartbeats 510000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 480
set_option synthInstance.maxHeartbeats 95000
open TreeVolume CoulombR3.Section3.Coordinates CoulombR3.Section3.Coordinates.Range
open Reduction.Blocks Replay
attribute [local instance high] Replay.liveEq
open NewtonI.Single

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
variable (r₁ : View P ch Mp C₀ B p l q x d o v t₀ use z₂)
variable (rel : Relates P B bg v)
variable {h f : Ed q} {b : H.verts}
structure Form (o : Orientation q) (h f : Ed q) (b : H.verts) : Prop where
  side : (o.father f = o.father h ∧ b = o.child h) ∨
         (o.father f = o.child h ∧ b = o.father h)
  free : loose (o.father h) (o.child h) (o.child f)

lemma Form.order (v : Form o h f b) (P : Trial A) :
    Sides (physicalEdge P q h) (o.father f) b := by
  rw [physical_eq P o]
  rcases v.side with ⟨m,l⟩|⟨m,l⟩ <;> rw [m,l]
  · exact (Edge.orientation (o.ne h)).symm
  exact Edge.orientation _

lemma Form.chord (g : Form o h f b) : q.tree.Adj b (o.father f) := by
  rcases g.side with ⟨m,l⟩|⟨m,l⟩ <;> rw [m,l]
  · exact (father_adj o h).symm
  exact father_adj o h

lemma Form.key (g : Form o h f b) : s(b,o.father f) = h.val := by
  rcases g.side with ⟨m,l⟩|⟨m,l⟩ <;> rw [m,l,o.names]
  exact Sym2.eq_swap

open Reduction
include r₁ in
lemma free_label (tree : q.tree.IsTree) (g : Form o h f b)
    (u : Specified P (physicalEdge P q h)) (w₀ : Live P (o.child f) (o.father f)) :
    ∀ i, ¬ Hard P (o.child f) i := by
  intro i k
  obtain ⟨z,rfl,z₁⟩ := r₁.contains k
  let L : q.tree.Walk b z := .cons g.chord (.cons (father_adj o f) (.cons z₁ .nil))
  let J := L.toSubgraph
  have eq : Reduction.edges J = {h.val,f.val,s(o.child f,z)} := by
    ext y
    simp [Reduction.edges,J,L,g.key,show s(o.father f,o.child f) = f.val from
      (Sym2.eq_swap.trans (o.names f).symm)]
    tauto
  have size : (Reduction.edges J).card ≤ 302 := by
    rw [eq]
    have hr := Finset.card_insert_le h.val ({f.val,s(o.child f,z)} : Finset _)
    have ht := Finset.card_insert_le f.val ({s(o.child f,z)} : Finset _)
    rw [Finset.card_singleton] at ht
    omega
  have t := r₁.low_tree J (Walk.toSubgraph_connected _) (tree.isAcyclic.subgraph _)
    (by rw [Set.ncard_eq_toFinset_card _ (Set.toFinite _)]; exact size)
  rw [eq] at t size
  have a : P.N^(8/25:ℝ) ≤ P.eventW (embedEdge H h.val) := strong r₁.ready.toPrefixOK u
  have b₀ : P.N^(-alpha0) ≤ P.eventW (embedEdge H f.val) :=
    (show _ ≤ P.w _ _ from w₀).trans_eq (physicalW P o _).symm
  have d : P.N^(7/10:ℝ) < P.eventW (embedEdge H s(o.child f,z)) := hard_event k
  have low : ∀ i ∈ ({h.val,f.val,s(o.child f,z)} : Finset _), P.N^(-alpha0) ≤ P.eventW (embedEdge H i) := by
    simp only [Finset.mem_insert,Finset.mem_singleton]
    rintro i (rfl|rfl|rfl)
    · exact (Real.rpow_le_rpow_of_exponent_le P.one (by norm_num [alpha0,beta0,gamma0])).trans a
    · exact b₀
    exact (Real.rpow_le_rpow_of_exponent_le P.one (by norm_num [alpha0,beta0,gamma0])).trans d.le
  have e₀ := forbid_hard _ (fun k => P.eventW (embedEdge H k))
    P.G.N_one (tiny_delta bg h₀) size low t (by simp) (by simp) a d
  rw [o.names] at e₀
  rcases Sym2.eq_iff.mp e₀ with m|m
  · exact g.free.2 m.1.symm
  exact g.free.1 m.2.symm

end
end NewtonI.Coarse.Single

