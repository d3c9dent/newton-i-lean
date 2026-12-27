import NewtonI.Coarse.Install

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

lemma count_tags (c : Frame p q) (a : Ready P ch Mp C₀ p l (pad q v) t₀)
    (m : ValidTag q P use tag) :
    taxes tag id ≤ (Gcut bg) := by
  obtain ⟨_,J,eq,_,rk,_⟩ := a.selected
  have t := markedInside_card J rk
  rw [eq,ranks_g] at t
  change (markedInside H (P.marked (nu bg))).card < (Gcut bg) at t
  apply le_trans _ t.le
  unfold taxes
  refine Finset.card_le_card_of_injOn (TreeVolume.label q) ?_ (label_injective q).injOn
  intro j hj
  exact fuse_mem_markedInside P (nu_eq a.toPrefixOK) H
    (embed_mem_edgeSet (edgeSet_mono c.within j.property)) (m.2 j (Finset.mem_filter.mp hj).2)

structure PriceReady (P : Trial A) (ch : FixedChoice bg err h₀) (Mp : ℕ) (C₀ : ℝ)
    (p : PinLedger.Plan H) (l : List (Replay.Move H.verts)) (q : Branch H)
    (use tag : Set (Ed q)) (a : ℝ) : Prop where
  atTime : ∃ v t₀, Ready P ch Mp C₀ p l (pad q v) t₀
  back : P.P.a.a = a
  tags : ValidTag q P use tag

def Assessment (bg : Physical.Background) (M τ : ℝ) (n k r t : ℕ) (a : ℝ≥0∞) :=
  a ≤ price M τ n k r t ∧ a ≤ price M τ n k r (Gcut bg)

lemma assess {M τ : ℝ} {n k r t : ℕ} {a : ℝ≥0∞}
    (b : a ≤ price M τ n k r t) (g : t ≤ (Gcut bg)) (hs : 1 ≤ (n:ℝ)) (hp : 0 ≤ τ) :
    Assessment bg M τ n k r t a := ⟨b,b.trans (price_mono g hs hp)⟩

end
end NewtonI.Coarse

