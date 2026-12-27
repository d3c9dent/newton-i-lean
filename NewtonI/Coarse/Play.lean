import NewtonI.Coarse.View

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

structure Played (B : Kit) (P : Trial A)
    (x : H.verts) (o : Orientation q) (v : Times q) (z₂ : Phases (Ed q) × PhasePoint)
    (D : RoughSpatialField) (F₁ : H.verts → ℝ → R3)
    (Y₁ : ∀ y, RoughLeg B.interval D.value (F₁ y)) (Z r : ℝ) : Prop where
  field : Field A B D
  signal : ∀ y, Source P y.val Z (F₁ y)
  root : vector (Y₁ x) r = z₂.2
  edge : ∀ j, vector (Y₁ (o.child j)) (v j)-vector (Y₁ (o.father j)) (v j) = z₂.1 j

variable (r₁ : View P ch Mp C₀ B p l q x d o v t₀ use z₂)
variable (run₁ : Played B P x o v z₂ D F₁ Y₁ Z ((lay p l q v t₀).anchor x))

def tick (v : Times q) (x y : H.verts) := pad q v s(x.val,y.val)
lemma tick_edge (b : q.tree.Adj x y) (v : Times q) :
    tick v x y = v ⟨s(x,y),b⟩ := pad_at v ⟨s(x,y),b⟩

include r₁ run₁ in
lemma Played.start :
    errAt P x (Y₁ x) ((lay p l q v t₀).anchor x) = 0 := by
  have t := run₁.root.trans r₁.eq.root
  have x₁ := congrArg Prod.fst t
  have v₁ := congrArg Prod.snd t
  simp only [vector] at x₁ v₁
  simp only [errAt,Physical.Prefix.X,Physical.Prefix.V,x₁,v₁,sub_self,norm_zero,add_zero]

include r₁ run₁ in
lemma Played.next {y₀ y₁ : H.verts} (a : q.tree.Adj y₀ y₁) :
    errAt P y₁ (Y₁ y₁) (max (tick v y₀ y₁) 0) ≤
      errAt P y₀ (Y₁ y₀) (max (tick v y₀ y₁) 0) + 4*(2*slip P.N) := by
  let e : Ed q := ⟨s(y₀,y₁),a⟩
  rw [tick_edge a]
  apply along _ _ r₁.ht run₁.field (run₁.signal _) (run₁.signal _) (r₁.timing e).1
  have l := r₁.crossing e
  rw [←run₁.edge e,Tree.actual] at l
  change ‖(vector (Y₁ y₁) (v e)-vector (Y₁ y₀) (v e)) -
    Restore.segment P y₁ y₀ (v e)‖ ≤ _
  rcases Sym2.eq_iff.mp (show s(y₀,y₁) = s(o.child e,o.father e) from o.names e) with h|h
  · rw [h.1,h.2,Tree.negate P,←neg_sub (vector (Y₁ (o.child e)) (v e)),neg_sub_neg,norm_sub_rev]
    exact l
  rw [h.1,h.2]
  exact l

end
end NewtonI.Coarse
