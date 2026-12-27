import NewtonI.Single.Sum
import NewtonI.Single.Hard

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

variable {r M₀ : ℕ} {b₁₀ : Ed q → RoughPin} {z₄ : PhasePoint}
  {anchor : (Ed q → RoughPin) → ℝ} {E : Set (TreeVolume.Config (Ed q))}
  {data : RoughFieldData B.Tbar B.T} {J : H.coe.Subgraph}
  {ν ω : Ed q → Measure RoughPin} {τ : ℝ} {s₁ : ℝ} {h : Ed q}
variable (env : Stage ch Mp C₀ A B data) (sc : Scheme bg h₀ p q x d)

def Distant (bg : Physical.Background) (o : Orientation q) (tree : q.tree.IsTree) (h : Ed q)
    (P : Trial A) (v : Times q) :=
  let free := loose (o.father h) (o.child h)
  ∃ a b, H.coe.Adj a b ∧ usable tree (o.father h) free a b ∧ Live P a b ∧
    (¬Long tree free a b → chordCycleLen q.tree s(a,b) ≤ 300 → Checks P bg o tree v a b)

lemma father_adj (o : Orientation q) (h : Ed q) : q.tree.Adj (o.father h) (o.child h) := by
  have t := h.property
  rw [o.names] at t
  exact (show q.tree.Adj (o.child h) (o.father h) from t).symm

include env sc in
theorem distant (away : Away o (o.father h))
    (law : ∀ i, Control B.Tbar B.T B.R B.M B.D (ω i))
    [∀ i, IsFiniteMeasure (ν i)] (agree : ∀ i, i ≠ h → ν i = ω i)
    (me : MeasurableSet E)
    (c : AdmitsPins ch Mp C₀ p l o x use B.Tbar d anchor E (Distant bg o tree h)) :
    ((Measure.pi ν).prod volume) E ≤ gain B H (ν h univ) := by
  refine fixed_gain (anchor:=anchor) (x:=x) env.certified sc.within tree away
    (father_adj o h) law agree me ?_
  intro b z hb
  obtain ⟨P,t₀,a,u,w,e,t,m,j⟩ := c b z hb
  obtain ⟨σ,k⟩ := getMarks P o
  let board := singleDesk tree (o.father h) σ (loose (o.father h) (o.child h)) u w
  have act : board.live P bg o (observedTimes b) := by
    refine ⟨k,?_⟩
    rintro _ _ ⟨rfl,rfl⟩
    exact ⟨m,fun v => j v.1 v.2⟩
  have b₀ := env.view sc a
  refine ⟨σ,u,w,e,t.2.1,t,⟨b₀.pattern k,?_⟩,?_⟩
  · rintro _ _ ⟨rfl,rfl⟩ g
    exact one_hard b₀ k tree (j g.1 g.2) g.2
  refine reroot_event b₀ (env.relates a) env.size (planted away tree b z)
    (plant_zero tree away b) env.field away act ?_
  rw [←a.time]
  exact reroot_correct data tree _ σ _ x (b₀.in_span x) z

end
end NewtonI.Coarse.Single
