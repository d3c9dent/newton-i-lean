import NewtonI.Coarse.Event
import NewtonI.Fan.Proposition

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

variable {r M₀ : ℕ}
def graph (P : Trial A) : SimpleGraph (Fin A.n) where
  Adj i j := i ≠ j ∧ Live P i j
  symm := by
    constructor
    intro i j h
    exact ⟨h.1.symm,h.2.trans_eq (P.ws i j)⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

def localGraph (P : Trial A) (H : Full A.n) := (graph P).induce H.verts

lemma fan_bound (h : Fan.Bound P.w M₀) : FanPathBound (graph P) M₀ := by
  intro x y j hj F paths dis
  let l := F.equivFin.symm
  have hit (i : Fin F.card) := path_to_fan hj (paths _ (l i).property).1 (paths _ (l i).property).2
  choose w hwalk using hit
  refine h (i:=x) (j:=y) (walk:=w) ⟨fun i => (hwalk i).1,
    fun e i => (hwalk i).2.1 e,?_,fun i a => ((hwalk i).2.2.2 a).2⟩
  intro i k hik a ha' b hb' he
  have hne : (l i).val ≠ (l k).val := fun e => hik (l.injective (Subtype.ext e))
  apply Finset.disjoint_left.mp (dis (l i).property (l k).property hne) ((hwalk i).2.2.1 a ha')
  exact he.symm ▸ (hwalk k).2.2.1 b hb'

lemma local_fan (H : Full A.n) (h : Fan.Bound P.w M₀) :
    FanPathBound (localGraph P H) M₀ :=
  restrict_fan (D:=localGraph P H) ⟨Subtype.val,fun h => h⟩ Subtype.val_injective (fan_bound h)

lemma live_edge (t : IsPresentChord q.tree tree (localGraph P H) s(a₁,b₁)) :
    Live P a₁ b₁ := by
  obtain ⟨a,b,r,_,_,g,_⟩ := t
  have pr : (graph P).Adj a b := g
  rcases Sym2.eq_iff.mp r with m|m
  · rw [m.1,m.2]; exact pr.2
  rw [m.1,m.2]
  exact pr.symm.2

lemma cycle_checked (o : Orientation q) (v : Times q)
    (t : IsPresentChord q.tree tree (localGraph P H) s(a₁,b₁))
    (p : ∀ j, OnPath tree a₁ b₁ j → v j ∉ P.pointBad (physicalEdge P q j) (d2 bg)) :
    Checks P bg o tree v a₁ b₁ := by
  intro j e
  have a := chain_cycle t e
  rw [o.names] at a
  exact ⟨(show (graph P).Adj (o.child j) (o.father j) from a).2,p j e⟩

def Several (P : Trial A) (bg : Physical.Background) (tree : q.tree.IsTree)
    (v : Times q) (r M₀ : ℕ) :=
  Fan.Bound P.w M₀ ∧
    ∃ J : Finset (Sym2 H.verts), J ⊆ CoulombR3.Section3.Coordinates.edges H.coe ∧
      packK (2*r) M₀ ≤ J.card ∧
      (∀ e ∈ J, IsPresentChord q.tree tree (localGraph P H) e) ∧
      ∀ a b, s(a,b) ∈ J → chordCycleLen q.tree s(a,b) ≤ 300 →
        ∀ j, OnPath tree a b j → v j ∉ P.pointBad (physicalEdge P q j) (d2 bg)

def ChordTest (P : Trial A) (bg : Physical.Background) (o : Orientation q) (v : Times q)
    (tree : q.tree.IsTree) (a b : H.verts) :=
  H.coe.Adj a b ∧ ¬ q.tree.Adj a b ∧ Live P a b ∧ (q.tree.dist a b < 8 → Checks P bg o tree v a b)

lemma ChordTest.live (t : ChordTest P bg o v tree a₁ b₁) (h : Marks P o σ)
    (x : H.verts) (free : H.verts → Prop)
    (u : ¬Long tree free a₁ b₁ → q.tree.dist a₁ b₁ < 8) :
    (singleDesk tree x σ free a₁ b₁).live P bg o v := by
  refine ⟨h,?_⟩
  rintro a b ⟨rfl,rfl⟩
  exact ⟨t.2.2.1,fun b => t.2.2.2 (u b.1)⟩

end
end NewtonI.Coarse
