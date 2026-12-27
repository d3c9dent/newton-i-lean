import NewtonI.Single.Align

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

variable {h f : Ed q} {b : H.verts}
variable {mode : Special} {cl : Times q → ℝ}
variable {board : Desk q (o.father h)} {δ : ℝ} {g' : H.verts → RoughPin}
variable {data : RoughFieldData B.Tbar B.T} {E : Set (H.verts → RoughPin)} 
  {μ : H.verts → Measure RoughPin}
def early (board : Desk q x) (B : Kit) (D : RoughSpatialField) (z : PhasePoint)
    (a b y : H.verts) :=
  launch B board D z a b (Far a) ∪ window a x ∪ window a y

lemma early_m (desk : Desk q x) (B : Kit) (D : RoughSpatialField) (z : PhasePoint)
    (a b y : H.verts) : MeasurableSet (early desk B D z a b y) := by
  have m (w : H.verts) : MeasurableSet (window a w) := measurableSet_le
    (((measurable_pi_apply a).fst.sub (measurable_pi_apply w).fst).abs) measurable_const
  exact ((launch_m (far_witness a)).union (m x)).union (m y)

lemma Form.outside (form : Form o h f b) (board : Desk q (o.father h)) :
    Outside board (o.child f) b := by
  have k : ¬ loose (o.father h) (o.child h) b := by
    rcases form.side with g|g <;> simp [loose,g.2]
  exact fun p => fixed_pair board.tree (father_adj o h) b k _ p form.free

theorem cut_price (c : Certified B data A.n) (law : ProductLaw B (o.father h) μ)
    (form : Form o h f b)
    (me : MeasurableSet E)
    (m : ∀ g ∈ E, Plain board (o.child f) ∧
      (g ∉ early board B data.field z₃ (o.child f) b (o.child h) →
        floorU A.n ≤ ‖(g (o.child f)).2.2‖ → CloseShot bg o h f b mode δ cl use board B data.field z₃ g))
    (fix : {v // ¬ loose (o.father h) (o.child h) v} → RoughPin) :
    charge μ fix E ≤ cost B q 1 := by
  rcases E.eq_empty_or_nonempty with rfl|⟨p,hp⟩
  · simp [charge,roughPinSection]
  have pl := (m p hp).1
  have r := terminal_fee (f:=fix) (z₃:=z₃) c law form.free pl (form.outside board)
  have u := clock_fee (f:=fix) c board.tree law form.free pl.1 form.free.1.symm
  have v := clock_fee (f:=fix) c board.tree law form.free pl.1 form.free.2.symm
  let F := early board B data.field z₃ (o.child f) b (o.child h)
  have e : charge μ fix F ≤ toll B q + toll B q + toll B q :=
    charge_union.trans (add_le_add (charge_union.trans (add_le_add r u)) v)
  have k : charge μ fix (E \ F) ≤ toll B q :=
    narrow_fee c board.tree law form.free pl.1 (me.diff (early_m ..))
      (narrow form pl (fun g h => (m g h.1).2 h.2))
  have s : E ⊆ F ∪ (E \ F) := fun g h => or_iff_not_imp_left.mpr fun f => ⟨h,f⟩
  refine (charge_sub s).trans (charge_union.trans ((add_le_add e k).trans (le_trans ?_ (total_toll c))))
  rw [show toll B q + toll B q + toll B q + toll B q = 4 * toll B q by ring]
  exact mul_le_mul' (by norm_num) le_rfl

end
end NewtonI.Coarse.Single
