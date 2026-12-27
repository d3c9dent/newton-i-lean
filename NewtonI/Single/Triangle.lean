import NewtonI.Single.Admission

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
variable (form : Form o h f b) (aw : Away o (o.father h))
    (tube : TubeBudget bg err)
    (a₀ : Triangle ch Mp C₀ p l o x use B.Tbar d anchor E h f b mode δ cl board.marks)
variable (law : ∀ i, Control B.Tbar B.T B.R B.M B.D (ω i))
    [∀ i, IsFiniteMeasure (ν i)] (agree : ∀ i, i ≠ h → ν i = ω i)
    (ma : Measurable anchor) (me : MeasurableSet E)

set_option maxRecDepth 1300
set_option maxHeartbeats 1750000

include form aw a₀ tube env sc law agree ma me

lemma pulled_bound :
    ((Measure.pi (assign board.tree (o.father h) ν)).prod volume)
      (pull board B data.field x o anchor E) ≤ ballCost B * (cost B q 1 * ν h univ) := by
  let μ := assign board.tree (o.father h) ν
  haveI : ∀ i, IsFiniteMeasure (μ i) := fun i => by unfold μ assign; split <;> infer_instance
  let ball := Metric.closedBall (0 : PhasePoint) B.C
  have m : MeasurableSet ball := measurableSet_closedBall
  let T := pull board B data.field x o anchor E
  have mt : MeasurableSet T := pull_m ma me
  let K := cost B q 1 * ν h univ
  change ((Measure.pi μ).prod volume) T ≤ _
  rw [Measure.prod_apply_symm mt]
  have t := fun {g z} (k : (g,z) ∈ T) => paid_point env sc form aw tube a₀ k
  calc
    _ ≤ ∫⁻ z, ball.indicator (fun _ => K) z ∂volume := by
      refine lintegral_mono fun z => ?_
      let F := (fun p => (p,z)) ⁻¹' T
      change Measure.pi μ F ≤ _
      by_cases k : z ∈ ball
      · rw [indicator_of_mem k]
        have e : MeasurableSet F := (measurable_id.prodMk measurable_const) mt
        refine sections board.tree aw agree e ?_
        exact cut_price env.certified (assignment board.tree (o.father h) law) form e
          (fun g u => (t u).2)
      have e : F = ∅ := Set.eq_empty_of_forall_notMem fun _ u => k (t u).1
      rw [e,measure_empty];exact bot_le
    _ = _ := by rw [lintegral_indicator m,setLIntegral_const,mul_comm];rfl

theorem triangle :
    ((Measure.pi ν).prod volume) E ≤ gain B H (ν h univ) := by
  have c : Fintype.card Unit ≤ 8^H.edgeSet.ncard := by
    rw [Fintype.card_unit]
    exact one_le_pow₀ (by decide)
  have b := pulled_bound env sc form aw tube a₀ law agree ma me
  refine le_trans ?_ (sum_cost env.certified q sc.within c (ν h univ))
  exact fuse_sheets (plant_mp board.tree aw ν)
    (fun _ : Unit => pull board B data.field x o anchor E) (fun _ => pull_m ma me) E me
    (fun _ r => reroot data board.tree (o.father h) board.marks (plant board.tree aw r) x (anchor r))
    (fun _ _ => reroot_mp ..) (fun _ _ e => ⟨(),pull_cover aw (in_range env sc a₀ e) e⟩) (fun _ => b)

end
end NewtonI.Coarse.Single
