import NewtonI.Tree.Rough

open Filter Set Function MeasureTheory Metric
open scoped Topology ENNReal NNReal Classical Sym2 ContDiff
open CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section3
namespace NewtonI.Tree
noncomputable section
set_option maxHeartbeats 1900000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 5500
set_option synthInstance.maxHeartbeats 95000
open NewtonI.Particles Physical Physical.Trial
open CoulombR3.Section3.Coordinates
open NewtonI.Coordinates SimpleGraph PinMoment Physical.PinLedger Physical.SyncPin Timing
open CoulombR3.Section3.Coordinates.Range
open Sync Reduction.Blocks Replay TreeVolume
variable {A : Cover.Family} {P Q : Trial A}
  {bg : Background} {err C₀ : ℝ} {h₀ : 0 < err} {ch : FixedChoice bg err h₀}
  {Mp : ℕ} {H : Full A.n} {p : PinLedger.Plan H} {q : Branch H}
  {l : List (Replay.Move H.verts)} {u : PairId A.n → ℝ} {t₀ : H.verts → ℝ}
  {x y z : H.verts} {d s C : ℝ} {L : Layout H.verts}
  {v : Times q} {o : Orientation q} {r : TreeVolume.Rows q x} {use : Set (Ed q)}
  {j : Extra q x → Cell} {a₀ : CoulombR3.Section2.Particles.State A.n}
  {z₀ z₁ : Phases H.verts} {w : FixedLabels p}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.fine Pins.Powers.levels Sync.size
attribute [local instance high] Replay.liveEq

variable {G B : ℝ}
open Restoration (castPin)
variable {e f : Edge A.n} {t : ℝ}
open Weights

variable {F : PriceData} {D : ℝ → ℝ} {a : ℝ} {j₀ : RoughPin}
open PriceData
variable {u₁ : R3} {r₀ : ℝ}
variable {j : RoughPin} {J : Set ℝ} {z₂ : PhasePoint} {k : ℕ}
open MeasureTheory
variable {M : ℝ}
open TreeVolume
variable {j₁ : Ed q}

lemma plain_price (c : Scheme bg h₀ p q x d) (a : Playback P bg p l)
    (g : q.tree.Adj y z) (f : ¬p.U.Adj y z) :
    P.eventW s(y.val,z.val) ≤ P.N^d := by
  have b : s(y,z) ∈ p.L := by
    by_contra hm
    exact f (deleteEdges_adj.mpr ⟨c.within g,hm⟩)
  have r := (a.ledger (u:=fun _ => 0) (t₀:=fun _ => 0)).1
  have n : s(y,z) ∈ covered l := by
    by_contra n
    have tm : s(y,z) ∈ q.tree.edgeSet := g
    rw [c.tree] at tm
    exact (a.missing _ b n).2.1 tm
  obtain ⟨j,hj,k,_,gm,B,i,_⟩ := Restoration.read_book r r n
  have jt : j < Pins.Powers.count (Gcut bg) := hj.trans_le
    (a.short.trans (step_budget a.valid))
  have g₀ := (Restore.pinB_le bg p.i j).trans c.band.1
  cases k with
  | weak e₀ =>
    have eq : s(y,z) = e₀ := Finset.mem_singleton.mp gm
    subst e₀
    obtain ⟨h₁,h₂,_⟩ := pin_stage bg a.valid.1 jt
    have v₀ : -pinA bg p.i j ≤ d := by linarith only [h₁,h₂,g₀,pinLevels_pos bg (p.i+1)]
    exact le_trans i (Real.rpow_le_rpow_of_exponent_le P.one v₀)
  | ordinary e₀ r₀ =>
    have eq : s(y,z) = e₀ := Finset.mem_singleton.mp gm
    subst e₀
    exact le_trans i.1 (Real.rpow_le_rpow_of_exponent_le P.one g₀)
  | group W =>
    obtain ⟨C,h,_,w⟩ := i _ gm
    exfalso
    apply isBridge_iff.mp (isAcyclic_iff_forall_adj_isBridge.mp c.isTree.2 g)
    apply around h.loop h.mem
    intro i j t n
    have ij : p.U.Adj i j := a.valid.2.2.2.2.2.2.2.2.2.2.2.1 (w (Finset.mem_erase.mpr ⟨n,t⟩))
    have sub : p.U ≤ q.tree := c.forest ▸ c.below
    exact Adj.reachable (deleteEdges_adj.mpr ⟨sub ij,n⟩)

lemma lost_price (c : Scheme bg h₀ p q x d) (a : Playback P bg p l)
    (o : Orientation q) (g : lost q j₁) : P.G.w (physicalEdge P q j₁) ≤ P.N^d := by
  have edge := j₁.property
  rw [o.names] at edge
  unfold lost at g
  rw [o.names,c.forest] at g
  change P.eventW (TreeVolume.label q j₁) ≤ _
  rw [oriented_key o]
  exact plain_price (y:=o.child j₁) (z:=o.father j₁) c a edge g

lemma span_small (b : Restore.Band bg d) : 0 < d ∧ d < 1/100 := by
  have v := lam_small bg
  norm_num at v
  exact ⟨(Restore.bPlus_pos bg).trans_le b.1,by linarith [b.2]⟩

lemma bridge_not_fast (c : Scheme bg h₀ p q x d) (a : Ready P ch Mp C₀ p l (pad q v) t₀)
    (o : Orientation q) (g : lost q j₁) :
    P.G.w (physicalEdge P q j₁) ≤ P.N^(7/10:ℝ) :=
  (lost_price c a.script o g).trans (Real.rpow_le_rpow_of_exponent_le P.one
    (by linarith [(span_small c.band).2]))

lemma speedOK_of_bridges (c : Frame p q) (a : Ready P ch Mp C₀ p l (pad q v) t₀)
    (g : ∀ i, lost q i → v i ∉ P.speedBad (physicalEdge P q i)) : speedOK P v := by
  intro i w
  by_cases h : lost q i
  · exact g i h
  have m : i.val ∈ p.U.edgeSet := by rw [←c.forest];exact not_not.mp h
  have f := a.atTime.ok _ m
  change P.ForestTime bg (physicalEdge P q i) (pad q v (TreeVolume.label q i)) at f
  rw [pad_at] at f
  exact f.speed w

end
end NewtonI.Tree



