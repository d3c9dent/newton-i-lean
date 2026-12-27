import NewtonI.Single.Sheet
import NewtonI.Coarse.Paper
import NewtonI.Tree.Paper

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
variable {a' : ℝ} {S : VP.NewtonSolution a' bg.T} {π : Ed q → Price}
set_option maxRecDepth 3400
set_option maxHeartbeats 1600000

def Quote (ch : FixedChoice bg err h₀) (a' : ℝ) (H : Full A.n)
    (h : Ed q) (π : Ed q → Price) (E : Set (TreeVolume.Config (Ed q))) :=
  ((Measure.pi (Tree.laws π)).prod volume) E ≤
    price (fixedMass ch a') 0 A.n H.edgeSet.ncard 1 0 * Tree.laws π h univ

include sc in
lemma charged (i : Installed ch C₀ S A.n) (cal : Calibrated ch Mp C₀ a' A.n)
    (m : Physical.Matches bg A A.n) (hu : A.D.B = S.base)
    (aw : Away o (o.father h)) (tube : TubeBudget bg err)
    (ta : Tariffs ch a' d p w q tag (some (h,mode)) π) (alone : tag ⊆ {h})
    (ma : Measurable anchor) (me : MeasurableSet E)
    (co : Sheet ch Mp C₀ p l o x use a' d anchor E h a₁ b₁ mode (df bg err) cl σ sc.isTree)
    (edge : H.coe.Adj a₁ b₁) (cut : ¬q.tree.Adj a₁ b₁) : Quote ch a' H h π E := by
  rcases E.eq_empty_or_nonempty with rfl|⟨⟨r,z⟩,e⟩
  · simp [Quote]
  obtain ⟨P,t₀,b,_⟩ := co _ _ e
  cases ta with
  | modified Q rep _ _ k mass same =>
    let ω := reduced (nu bg) tag (Tree.laws (defaultPrices Q ch a' d q tag))
    have law := i.pay cal m Q b.ready.toPrefixOK b.back sc.band q tag
    let ν := Tree.laws (swapPrice Q ch a' d q tag h mode)
    have agree : ∀ j, j ≠ h → ν j = ω j := by
      intro j n
      have t : j ∉ tag := fun y => n (alone y)
      simp [ν,ω,reduced,factor,t,same j n]
    haveI : ∀ j, IsFiniteMeasure (ν j) := by
      intro j
      constructor
      rcases eq_or_ne j h with rfl|n
      · exact lt_of_le_of_lt mass ENNReal.ofReal_lt_top
      rw [agree j n]
      exact lt_of_le_of_lt (law j).mass ENNReal.ofReal_lt_top
    have law' : ∀ j, Control i.kit.Tbar i.kit.T i.kit.R i.kit.M i.kit.D (ω j) := law
    have env' : Stage ch Mp C₀ A i.kit S.toRoughFieldData := i.stage cal m hu
    have co' : Sheet ch Mp C₀ p l o x use i.kit.Tbar d anchor E h a₁ b₁ mode
        (df bg err) cl σ sc.isTree := co
    have t := sheet_bound (ν:=ν) (ω:=ω) env' sc aw tube law' agree ma me co' edge cut
    exact t


end
end NewtonI.Coarse.Single

