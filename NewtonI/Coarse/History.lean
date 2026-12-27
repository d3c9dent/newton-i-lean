import NewtonI.Coarse.Accuracy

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
lemma hard_event (h : Hard P i i₀) : threshold P.N < P.eventW s(i,i₀) := by
  rw [eventW,Trial.label,edge_pair _ (hard_ne h)]
  change threshold P.N < Mask.weight P.G.w i i₀ at h
  rwa [Mask.value _ (hard_ne h)] at h

lemma hard_edge (o : Orientation q) (h : Hard P (o.child j) (o.father j)) :
    threshold P.N < P.G.w (physicalEdge P q j) := by
  change threshold P.N < P.eventW (TreeVolume.label q j)
  rw [oriented_key o]
  exact hard_event h

namespace View
variable (r₁ : View P ch Mp C₀ B p l q x d o v t₀ use z₂)
include r₁

lemma conflict {f : Edge A.n} (a : P.G.adj e f) (h : threshold P.N < P.G.w e)
    (g : threshold P.N < P.G.w f) : False := by
  have t := (r₁.setup.base.graphs rfl P r₁.ready.rankOK).2.1
  have u := P.adjacent_prod_tree t e f a
  have b : 0 < threshold P.N := Real.rpow_pos_of_pos P.nn _
  have v := (mul_lt_mul h g.le b (b.le.trans h.le)).trans_le u
  unfold threshold at v
  rw [← Real.rpow_add P.nn] at v
  exact (Real.rpow_le_rpow_of_exponent_le P.one (by linarith only [ch.hTree])).not_gt v

lemma partner (h : Hard P i i₀) (k : Hard P i i₁) : i₀ = i₁ := by
  by_contra ne
  have f := hard_event h
  have g := hard_event k
  rw [eventW,Trial.label,edge_pair _ (hard_ne h)] at f
  rw [eventW,Trial.label,edge_pair _ (hard_ne k)] at g
  exact r₁.conflict (P.adj.mpr (Edge.adjacent (hard_ne h) (hard_ne k) ne)) f g

lemma unpaired (h : threshold P.N < P.G.w e) : ¬ P.G.fuse P.L e := by
  intro f
  have t := (P.proposition_local r₁.ready.stop).fusion e f |>.2.2.1
  rw [nu_eq r₁.ready.toPrefixOK] at t
  exact h.not_ge (t.trans (Real.rpow_le_rpow_of_exponent_le P.one
    (by linarith only [nu_short bg])))

lemma enclosed (h : Hard P y i) : H.Adj y.val i := by
  obtain ⟨J,sub,b⟩ := r₁.ready.boundary
  by_contra ne
  have t : touching29 J.1.sub s(y.val,i) := by
    rw [sub]
    exact ⟨ne,y,i,rfl,y.property,(top_adj _ _).mpr (hard_ne h)⟩
  have w := hard_event h
  have u := Real.rpow_le_rpow_of_exponent_le P.one
    (show 2*eps bg err ≤ 7/10 by linarith only [ch.hTen])
  by_cases g : ∀ a ∈ s(y.val,i), a ∈ J.1.sub.verts
  · have v : min (P.eventW s(y.val,i)) (P.N^zeta bg) ≤ P.N^(2*eps bg err-alpha bg) :=
      (b.2 _ t).1 g
    have b₁ := Real.rpow_lt_rpow_of_exponent_lt P.G.N_one ch.hEpsZeta
    have b₂ := Real.rpow_le_rpow_of_exponent_le P.one
      (show 2*eps bg err-alpha bg ≤ 2*eps bg err by linarith only [alpha_pos bg])
    exact (lt_min (u.trans_lt w) b₁).not_ge (v.trans b₂)
  exact w.not_ge (((b.2 _ t).2 g).trans u)

end View

end
end NewtonI.Coarse
