import NewtonI.Single.Form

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
variable {mode : Special} {cl : Times q → ℝ}
def slot (h : Ed q) (use : Set (Ed q)) (cl : Times q → ℝ) (v : Times q) :=
  if h.val ∈ q.order.R.edgeSet ∧ h ∉ use then cl v else max (v h) 0

def unbend (h : Ed q) (use : Set (Ed q)) (v : Times q) (z : PhasePoint) :=
  if h.val ∈ q.order.R.edgeSet ∧ h ∉ use then z else (pre (v h,z)).2

def Spec (P : Trial A) (h : Ed q) (mode : Special) (δ : ℝ) (v : Times q) :=
  match mode with
  | .binary => P.P.tiny (physicalEdge P q h)
  | .depth r => h.val ∈ q.order.forest.edgeSet ∧
      ∃ (s : P.Stopped) (g : DepthBand P (physicalEdge P q h) r δ),
        v h ∈ P.traverse s g.deep

lemma Spec.at_pin {δ : ℝ} (m : Spec P h mode δ v) :
    PinAt P (physicalEdge P q h) (v h) := by
  cases mode with
  | binary => exact .inl m
  | depth r =>
    obtain ⟨_,s,u,k⟩ := m
    exact .inr ⟨s,u.deep,u.above,k⟩

lemma Spec.kind {δ : ℝ} (m : Spec P h mode δ v) (n : Spec Q h mode δ v) :
    P.P.tiny (physicalEdge P q h) ↔ Q.P.tiny (physicalEdge P q h) := by
  cases mode with
  | binary => exact iff_of_true m n
  | depth r =>
    obtain ⟨_,_,a,_⟩ := m
    obtain ⟨_,_,b,_⟩ := n
    exact iff_of_false a.passing.2 b.passing.2

include r₁ in
lemma slot_value {δ : ℝ} (m : Spec P h mode δ v)
    (co : (lay p l q v t₀).anchor (o.child h) = cl v) :
    slot h use cl v ∈ P.P.J ∧ PinAt P (physicalEdge P q h) (slot h use cl v) ∧
    pointAt (H:=H) P (o.child h) (o.father h) (slot h use cl v) = unbend h use v (z₂.1 h) := by
  have keep : h.val ∈ q.order.forest.edgeSet := by
    cases mode with
    | binary => exact not_not.mp (distinguished_kept r₁.scheme r₁.ready o (P.binary_fuse m))
    | depth r => exact m.1
  unfold slot unbend
  rw [r₁.eq.kept _ keep,pinData]
  by_cases j : h.val ∈ q.order.R.edgeSet ∧ h ∉ use
  · simp only [ite_eq_left j,co,and_true]
    refine ⟨co ▸ r₁.anchor _,?_⟩
    cases mode with
    | binary => exact .inl m
    | depth r =>
      obtain ⟨_,_,k,_⟩ := m
      exact (k.outside r₁.ready.toPrefixOK (paired_fuse r₁.scheme.toFrame r₁.ready o j.1)).elim
  simp only [ite_eq_right j,Tree.actual,Restore.segment,pre_cast]
  refine ⟨(r₁.timing h).2,?_,rfl⟩
  cases mode with
  | binary => exact .inl m
  | depth r =>
    obtain ⟨_,s,k,p⟩ := m
    rw [max_eq_left (P.traverse_subset s k.deep p).1]
    exact .inr ⟨s,k.deep,k.above,p⟩

lemma zero_phase {t : ℝ}
    (m : pointAt (H:=H) P (o.child h) (o.father h) t = pointAt (H:=H) Q (o.child h) (o.father h) t) :
    Slow.x P Q (physicalEdge P q h) t = 0 ∧ Slow.w P Q (physicalEdge P q h) t = 0 := by
  rw [physical_eq P o,Slow.x,Slow.w]
  rcases Edge.orientation (o.ne h) with ⟨a,b⟩|⟨a,b⟩ <;> rw [a,b,sub_eq_zero,sub_eq_zero]
  · exact ⟨congrArg Prod.fst m,congrArg Prod.snd m⟩
  have z := congrArg Neg.neg m
  unfold pointAt at z
  rw [neg_sub,neg_sub] at z
  exact ⟨congrArg Prod.fst z,congrArg Prod.snd z⟩

end
end NewtonI.Coarse.Single

