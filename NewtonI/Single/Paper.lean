import NewtonI.Single.Tariff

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


set_option maxRecDepth 3400
set_option maxHeartbeats 1300000

/-- Newton-I, §7.5. On each Borel piece of the admitting integral fix a chord,
the hard pattern and the anchor rule. The exceptional law retains its full mass. -/
theorem p_singlechord (ch : FixedChoice bg err h₀) (Mp : ℕ) (C₀ : ℝ)
    {a' : ℝ} (S : VP.NewtonSolution a' bg.T) (tube : TubeBudget bg err) :
    ∀ᶠ n : ℕ in atTop, Calibrated ch Mp C₀ a' n →
      ∀ {A : Cover.Family}, Physical.Matches bg A n → A.D.B = S.base →
        ∀ {H : Full A.n} {p : PinLedger.Plan H} {l : List (Replay.Move H.verts)}
          {q : Branch H} {x : H.verts} {d : ℝ} {o : Orientation q} {use tag : Set (Ed q)}
          {w : FixedLabels p} {h : Ed q} {mode : Special} {π : Ed q → Price}
          {anchor : (Ed q → RoughPin) → ℝ} {E : Set (TreeVolume.Config (Ed q))}
          {cl : Times q → ℝ} {σ : Finset (Ed q)} {y z : H.verts},
          (sc : Scheme bg h₀ p q x d) → Away o (o.father h) →
          Tariffs ch a' d p w q tag (some (h,mode)) π → tag ⊆ {h} →
          Measurable anchor → MeasurableSet E →
          Sheet ch Mp C₀ p l o x use a' d anchor E h y z mode (df bg err) cl σ sc.isTree →
          H.coe.Adj y z → ¬q.tree.Adj y z → Quote ch a' H h π E := by
  filter_upwards [install ch C₀ S] with n i cal A m u H p l q x d o use tag w h mode π
    anchor E cl σ y z sc aw ta alone ma me co edge cut
  have eq := m.1
  subst n
  exact charged sc i.some cal m u aw tube ta alone ma me co edge cut

end
end NewtonI.Coarse.Single
