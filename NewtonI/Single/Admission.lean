import NewtonI.Single.Pull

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

variable {r M₀ : ℕ} {b₁₀ : Ed q → RoughPin} {z₄ : PhasePoint}
  {anchor : (Ed q → RoughPin) → ℝ} {E : Set (TreeVolume.Config (Ed q))}
  {data : RoughFieldData B.Tbar B.T} {J : H.coe.Subgraph}
  {ν ω : Ed q → Measure RoughPin} {τ : ℝ} {s₁ : ℝ} {h : Ed q}
variable (env : Stage ch Mp C₀ A B data) (sc : Scheme bg h₀ p q x d)
variable {f : Ed q} {b : H.verts} {mode : Special} {cl : Times q → ℝ}
  {board : Desk q (o.father h)} {δ : ℝ}
def Triangle (ch : FixedChoice bg err h₀) (Mp : ℕ) (C₀ : ℝ)
    (p : PinLedger.Plan H) (l : List (Replay.Move H.verts)) (o : Orientation q)
    (x : H.verts) (use : Set (Ed q)) (a d : ℝ) (anchor : (Ed q → RoughPin) → ℝ)
    (E : Set (TreeVolume.Config (Ed q))) (h f : Ed q) (b : H.verts)
    (mode : Special) (δ : ℝ) (cl : Times q → ℝ) (σ : Finset (Ed q)) :=
  ∀ r z, (r,z) ∈ E → ∃ P : Trial A, ∃ t₀,
    Sampled P ch Mp C₀ p l o x use a d r z (anchor r) t₀ ∧
    Watch P bg o h f b mode δ cl σ (observedTimes r) (lay p l q (observedTimes r) t₀)

variable (form : Form o h f b) (aw : Away o (o.father h))
    (tube : TubeBudget bg err)
    (a₀ : Triangle ch Mp C₀ p l o x use B.Tbar d anchor E h f b mode δ cl board.marks)

include env sc a₀ in
lemma in_range (k : (b₁₀,z₄) ∈ E) : anchor b₁₀ ∈ B.interval := by
  obtain ⟨P,t₀,s,_⟩ := a₀ _ _ k
  rw [←s.time]
  exact (env.view sc s).in_span _

set_option maxRecDepth 1900
set_option maxHeartbeats 1250000

include form aw a₀ tube env sc in
lemma paid_point (m : (g,z₃) ∈ pull board B data.field x o anchor E) :
    z₃ ∈ closedBall (0:PhasePoint) B.C ∧ Plain board (o.child f) ∧
      (g ∉ early board B data.field z₃ (o.child f) b (o.child h) →
        floorU A.n ≤ ‖(g (o.child f)).2.2‖ →
        CloseShot bg o h f b mode δ cl use board B data.field z₃ g) := by
  let r := readPins o g
  let a := readRoot board B data.field x o anchor (g,z₃)
  have u : (r,a) ∈ E := m.2
  obtain ⟨P,t₀,s,k⟩ := a₀ _ _ u
  have v := env.view sc s
  have fit : IndexFit o (observedTimes r) (observedData r a) g := fun j => rfl
  have o₁ : vector (legs B board.tree (o.father h) board.marks data.field z₃ g x)
      ((lay p l q (observedTimes r) t₀).anchor x) = (observedData r a).2 := by
    rw [s.time]
    have ra : anchor r ∈ B.interval := in_range env sc a₀ u
    change _ = board.path B data.field (g,z₃) x (rootTime B (anchor r))
    rw [show rootTime B (anchor r) = ⟨_,ra⟩ from projIcc_of_mem _ ra]
    rfl
  have good := global_check v (env.relates s) env.size k.marks fit m.1 env.field o₁ aw
  have run := replay v (env.relates s) k.marks fit env.field o₁ aw
  have root := root_at_zero B board.tree (o.father h) board.marks data.field z₃ g
  rw [legs_zero] at root
  exact ⟨root ▸ (good _).2.1,ordinary v form k,
    close_gate v (env.relates s) form env.size fit run k m.1
      (get_rates v env.certified.fit.1.toLarge tube) good⟩

end
end NewtonI.Coarse.Single
