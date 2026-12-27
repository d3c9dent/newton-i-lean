import NewtonI.Coarse.Fan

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

variable {r M₀ : ℕ} {b₁₀ : Ed q → RoughPin} {z₄ : PhasePoint}
  {anchor : (Ed q → RoughPin) → ℝ} {E : Set (TreeVolume.Config (Ed q))}
  {data : RoughFieldData B.Tbar B.T} {J : H.coe.Subgraph}
  {ν : Ed q → Measure RoughPin} {τ : ℝ} {s₁ : ℝ}

structure Stage (ch : FixedChoice bg err h₀) (Mp : ℕ) (C₀ : ℝ) (A : Cover.Family)
    (B : Kit) (data : RoughFieldData B.Tbar B.T) : Prop where
  setup : Calibrated ch Mp C₀ B.Tbar A.n
  matchA : Physical.Matches bg A A.n
  field : Field A B data.field
  certified : Certified B data A.n
  big : Rough.Large (A.n:ℝ) (allowance bg A.n)
  size : Bounds bg h₀ C₀ A.n B data.field
  guess : ∀ P : Trial A, P.q = qChoice bg err h₀ → P.Stopped → Guess P B bg

structure Sampled (P : Trial A) (ch : FixedChoice bg err h₀) (Mp : ℕ) (C₀ : ℝ)
    (p : PinLedger.Plan H) (l : List (Replay.Move H.verts)) (o : Orientation q)
    (x : H.verts) (use : Set (Ed q)) (a d : ℝ) (b : Ed q → RoughPin) (z : PhasePoint)
    (s : ℝ) (t₀ : H.verts → ℝ) : Prop where
  ready : Ready P ch Mp C₀ p l (pad q (observedTimes b)) t₀
  centered : Centered P bg (observedTimes b)
  back : P.P.a.a = a
  eq : MatchesPins o x use (observedTimes b) (lay p l q (observedTimes b) t₀)
    (rad H d) P (observedData b z)
  time : (lay p l q (observedTimes b) t₀).anchor x = s

variable (env : Stage ch Mp C₀ A B data) (sc : Scheme bg h₀ p q x d)
  (rec₁ : Sampled P ch Mp C₀ p l o x use B.Tbar d b₁₀ z₄ s₁ t₀)
namespace Stage
include env rec₁
lemma relates : Relates P B bg (observedTimes b₁₀) := by
  have z := env.big
  exact ⟨env.guess P rec₁.ready.choice rec₁.ready.stop,rec₁.centered,
    (absorb P.one ((z.unit z.xp.le le_rfl).pow 4) (by decide)).trans env.size.c,z⟩

include sc
lemma view : View P ch Mp C₀ B p l q x d o (observedTimes b₁₀) t₀ use (observedData b₁₀ z₄) :=
  ⟨sc,env.setup,env.matchA,rec₁.ready,rec₁.back,env.field.time,rec₁.eq⟩

lemma place (away : Away o x) (j : Desk q x) (t : j.live P bg o (observedTimes b₁₀))
    (u : ∀ a b, j.short a b → chordCycleLen q.tree s(a,b) ≤ 300)
    (fit : IndexFit o (observedTimes b₁₀) (observedData b₁₀ z₄) g) (r : g x = 0) :
    j.sound ∧ g ∈ j.event B data.field (image39 B data.field j g s₁ z₄) := by
  have e := env.view sc rec₁
  refine ⟨e.certify t u,?_⟩
  rw [←rec₁.time]
  exact e.event (env.relates rec₁) env.size fit r env.field away t
end Stage

def AdmitsPins (ch : FixedChoice bg err h₀) (Mp : ℕ) (C₀ : ℝ)
    (p : PinLedger.Plan H) (l : List (Replay.Move H.verts)) (o : Orientation q)
    (x : H.verts) (use : Set (Ed q)) (a d : ℝ) (anchor : (Ed q → RoughPin) → ℝ)
    (E : Set (TreeVolume.Config (Ed q))) (test : Trial A → Times q → Prop) :=
  ∀ b z, (b,z) ∈ E → ∃ P : Trial A, ∃ t₀,
    Sampled P ch Mp C₀ p l o x use a d b z (anchor b) t₀ ∧ test P (observedTimes b)

def OneTest (bg : Physical.Background) (o : Orientation q) (tree : q.tree.IsTree)
    (P : Trial A) (v : Times q) :=
  ∃ y z, ChordTest P bg o v tree y z

end
end NewtonI.Coarse
