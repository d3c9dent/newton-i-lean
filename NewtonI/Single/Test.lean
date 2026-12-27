import NewtonI.Single.Orient

open Filter Set Function MeasureTheory Metric SimpleGraph
open scoped ENNReal NNReal Interval Topology Sym2 Classical
open CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section3
namespace NewtonI.Coarse.Single
noncomputable section
set_option maxHeartbeats 2100000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 6600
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
variable (c₀ : Bounds bg h₀ C₀ A.n B D)
  (h : Marks P o σ) (fit : IndexFit o v z₂ g) (base : g y₁ = 0)
  (fld : Field A B D) (hr : (lay p l q v t₀).anchor x ∈ B.interval)
  (hn : vector (legs B tree y₁ σ D z₃ g x) ((lay p l q v t₀).anchor x) = z₂.2)

set_option maxHeartbeats 640000
set_option maxRecDepth 400


include r₁ rel h fit fld hn in
theorem replay (away : Away o y₁) :
    Played B P x o v z₂ D (pulses B tree y₁ σ g).force
      (legs B tree y₁ σ D z₃ g) ((allowance bg A.n)^4) ((lay p l q v t₀).anchor x) :=
  Played.mk fld (impulses r₁ rel tree away h fit)
    hn (fun j => legs_edge B tree away σ D z₃ fit j (r₁.timing j).1)

include r₁ rel c₀ h fit base fld hn in
theorem global_check (away : Away o y₁) :
    roughGlobal q.tree tree y₁ D (pulses B tree y₁ σ) B.zero
      (fun _ => z₃) (safe B tree y₁ σ) B.C g := by
  let Y₁ := legs B tree y₁ σ D z₃ g
  have w := replay r₁ rel h fit fld hn away
  have a := rel.big
  have m := a.unit a.xp.le le_rfl
  have nn := (m.pow 2).add (a.fixed zero_le_one (by norm_num))
  intro y
  have init : ‖vector (Y₁ y) 0‖ ≤ allowance bg A.n^2+1 := by
    have diff := (Played.close r₁ w a y P.P.zero).trans (allowance_one P.one)
    rw [norm_sub_rev] at diff
    exact (norm_le_norm_sub_add _ (P.P.z 0 y)).trans
      (by rw [add_comm];exact add_le_add (r₁.bounded rel c₀ y P.P.zero) diff)
  refine ⟨admissible_child r₁ rel c₀ h fit base tree away y,?_,?_⟩
  · rw [Metric.mem_closedBall,dist_zero_right,←legs_zero]
    exact init.trans ((absorb P.one nn (by decide)).trans c₀.c)
  intro s hs
  have dc := (nn.add (a.unit D.bound_nonneg c₀.field)).add (m.pow 4)
  exact (source_speed (Y₁ y) (w.signal y) r₁.ht hs).trans
    ((add_le_add (add_le_add ((norm_snd_le _).trans init) le_rfl) le_rfl).trans
      ((absorb P.one dc (by decide)).trans c₀.c))

variable {board : Desk q y₁}

include r₁ rel c₀ fit base fld in
theorem reroot_event (away : Away o y₁) (v₀ : board.live P bg o v)
    (eq : vector (legs B board.tree y₁ board.marks D z₃ g x)
      ((lay p l q v t₀).anchor x) = z₂.2) :
    g ∈ board.event B D z₃ := by
  have c := global_check r₁ rel c₀ v₀.1 fit base fld eq away
  have run := replay r₁ rel v₀.1 fit fld eq away
  refine ⟨c,fun a b l => ?_⟩
  obtain ⟨u,h⟩ := v₀.2 _ _ l
  obtain ⟨t,k,bnd⟩ := Played.meet r₁ run rel c₀ u
  have kt : t ∈ Icc 0 B.T := ⟨k.1,k.2.trans (P.P.duration.trans_eq r₁.time.symm)⟩
  refine ⟨⟨t,kt,bnd⟩,fun m =>
    ⟨fun y _ => (c y).1,fun _ _ y _ => (c y).1,fun y _ => (c y).2.2,
      ?_,t,kt,bnd,fun y z on₁ => ?_⟩⟩
  · intro y i
    obtain ⟨j,u,rfl⟩ := away.uses board.tree y i
    rw [fit]
    exact r₁.shifted rel c₀ (h m j u).1 (h m j u).2
  exact apart_child r₁ rel c₀ v₀.1 fit run away board.tree _ _ on₁.1 k

end
end NewtonI.Coarse.Single

