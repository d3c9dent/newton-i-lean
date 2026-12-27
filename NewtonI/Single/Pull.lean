import NewtonI.Single.Gate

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

variable {desk : Desk q y}
def readRoot (desk : Desk q y) (B : Kit) (D : RoughSpatialField) (x : H.verts)
    (o : Orientation q) (anchor : (Ed q → RoughPin) → ℝ) (s : Desk.Tape H) :=
  desk.path B D s x (rootTime B (anchor (readPins o s.1)))

def pull (desk : Desk q y) (B : Kit) (D : RoughSpatialField) (x : H.verts)
    (o : Orientation q) (anchor : (Ed q → RoughPin) → ℝ) (E : Set (TreeVolume.Config (Ed q))) :=
  {s : Desk.Tape H | s.1 y = 0 ∧ (readPins o s.1,readRoot desk B D x o anchor s) ∈ E}

lemma pull_m (ma : Measurable anchor) (me : MeasurableSet E) :
    MeasurableSet (pull desk B D x o anchor E) := by
  have f : Measurable fun s : Desk.Tape H => readPins o s.1 :=
    Measurable.of_eval fun i => (measurable_pi_apply (o.child i)).comp measurable_fst
  have t : Measurable fun s : Desk.Tape H => (rootTime B (anchor (readPins o s.1))).val :=
    (continuous_subtypeVal.comp continuous_projIcc).measurable.comp (ma.comp f)
  have m : Measurable (readRoot desk B D x o anchor) :=
    D.pulse_flow_measurable
      (g:=fun s : Desk.Tape H => (pulses B desk.tree y desk.marks s.1).force x)
      (desk.current_m B x) (fun s => (pulses B desk.tree y desk.marks s.1).integrable x)
      measurable_const t (fun _ => B.zero) (fun s => (rootTime B _).property) (desk.phase_m B D x)
  exact (((measurable_pi_apply y).comp (measurable_fst (β:=PhasePoint))) (measurableSet_singleton 0)).inter
    ((f.prodMk m) me)

lemma pull_cover (aw : Away o y) (s : anchor b₁₀ ∈ B.interval)
    (m : (b₁₀,z₄) ∈ E) :
    (plant desk.tree aw b₁₀,
      reroot data desk.tree y desk.marks (plant desk.tree aw b₁₀) x (anchor b₁₀) z₄) ∈
      pull desk B data.field x o anchor E := by
  refine ⟨plant_zero ..,?_⟩
  have k : readPins o (plant desk.tree aw b₁₀) = b₁₀ := funext (plant_at desk.tree aw b₁₀)
  unfold readRoot
  dsimp only
  rw [k,show rootTime B (anchor b₁₀) = ⟨_,s⟩ from projIcc_of_mem _ s]
  have rr := (show desk.path B data.field (plant desk.tree aw b₁₀,
      reroot data desk.tree y desk.marks (plant desk.tree aw b₁₀) x (anchor b₁₀) z₄)
        x (anchor b₁₀) = z₄ from reroot_correct data desk.tree y desk.marks _ x s z₄)
  rwa [rr]

end
end NewtonI.Coarse.Single
