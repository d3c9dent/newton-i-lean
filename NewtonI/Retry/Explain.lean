import NewtonI.Retry.Start
import NewtonI.Retry.Menu

open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal Sym2
namespace NewtonI.Retry
open CoulombR3.Section1 CoulombR3.Section2 SimpleGraph CoulombR3.Section3
open NewtonI.Particles Physical Physical.Trial Timing
noncomputable section
set_option maxHeartbeats 1650000
set_option synthInstance.maxHeartbeats 110000
set_option maxRecDepth 5000
set_option synthInstance.maxSize 8192
open CoulombR3.Section3.Coordinates NewtonI.Coordinates Physical.PinLedger Physical.SyncPin
open CoulombR3.Section3.Coordinates.Range
open CoulombR3.Section2.Sync Reduction Reduction.Blocks Replay TreeVolume NewtonI.Tree FirstEquality
attribute [local instance high] Replay.liveEq
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine Sync.size
variable {A : Cover.Family} {P Q : Trial A} {bg : Physical.Background}
  {err C₀ a C D G c B : ℝ} {h₀ : 0 < err} {ch : FixedChoice bg err h₀}
  {n k Mp g : ℕ} {H : Full A.n} {p : PinLedger.Plan H} {q : Branch H}
   {t₀ : H.verts → ℝ}
   {o : Orientation q} {use : Set (Ed q)}
open Pair hiding power
open Weights Passage NewtonI.Plain
open scoped NewtonI.Descent
variable {e : Edge A.n} {i : Ed q}
  {X : Sample A.n → Trial A} {E : Set (Sample A.n)} {δ : ℝ} {σ : Arc.Parameters}
open NewtonI.Seed
open NewtonI.Speed

variable {I J : Full A.n} {t : Pass bg h₀ H} {d : Badge A t}
variable {v₁ : TreeVolume.Times t.q} {e₁ : Sym2 t.J.verts}
open Specification (Route delta extra inverseTree inflate)
variable {y : Sample A.n} {U : Set (Pins.Times A.n)}
variable {r : Bid A t.q} {tm : Timer t}
variable {Z : Set (TreeVolume.Config (Ed t.q))} {z : TreeVolume.Config (Ed t.q)}
open Coarse
open FirstEquality (power)
open Specification (focus Core focus_meas slicePins combine project_combine PinsOut PinsIn extendIn)
variable {F : NewtonBackground} {J₀ : ℝ≥0∞}

open VelocityTest (keptSet Two upEdge downEdge imageEdge sub_product)
variable {e₀ f : PairId A.n} {M x ζ ρ h : ℝ}
open VelocityTest (code code_mem place)
variable {i₀ i₁ : Fin A.n} {r₀ s W : ℝ}
variable {P₁ : Trial A} {z' : TreeVolume.Config (Ed t.q)}
  {u v y₁ : t.J.verts}
open Specification (twig)
variable {b b' : t.J.verts → RoughPin} {z₀ : PhasePoint}
open Specification (replant_at)
variable {S : Set (Inside t)} {j : Core t.q t.J}
open NewtonI.Tree.PriceData
open VelocityTest (many)
variable {K : ℝ≥0∞}
open Specification (insideCost)
variable {test : Trial A → Prop} {b₀ : Stop.Known X (qChoice bg err h₀) σ}

variable {f₁ : Edge A.n} {R : ℝ}
variable {j₀ : ℕ}
open Specification (closed shrink twig_dist twig_parent twig_child shrink_matches)
variable {L : RoughSpatialField} {kit : Kit} {graph : SimpleGraph t.J.verts}
  {data : RoughFieldData kit.Tbar kit.T} {marks : Finset (Ed t.q)}

open VelocityTest (InternallyTree)
lemma explain (w : Venue X E ch Mp C₀ C a) (hy : y ∈ E)
    (n : Extra ch C₀ a A.n) (b : Stop.Known X (qChoice bg err h₀) σ)
    (ad : e.Adj f₁) (r : Returns (X y) e f₁) :
    Explained (menu b) (X y) ch Mp y := by
  let P := X y
  have s := w.prior y hy
  obtain ⟨I,i,eq,l,wt,low⟩ := started s ad r n.small
  obtain ⟨J,g⟩ := Seed.grow s w.tuned i
  have incl : I ≤ J := g.ended.2.2.1
  have m : key e ∈ J.edgeSet := VelocityTest.sub_edge incl
    ((Set.Finite.mem_toFinset _).mp (show key e ∈ Reduction.edges I by rw [eq]; simp))
  have q : key f₁ ∈ J.edgeSet := VelocityTest.sub_edge incl
    ((Set.Finite.mem_toFinset _).mp (show key f₁ ∈ Reduction.edges I by rw [eq]; simp))
  refine Speed.explained g s w.tuned w.matched ?_
  intro H t ag hJ cut
  subst J
  have paid : coreInv P t ≤ P.N ^ purchase bg := by
    have h : rate bg t.cut = Restore.bPlus bg := by rw [cut];rfl
    exact one_edge ag s.toPrefixOK (h.trans_lt (show Restore.bPlus bg < heavy bg by
      linarith only [peak bg,small_b bg,(reserves bg).1])) q wt (debt g l)
  by_cases h : InternallyTree t
  · exact deliver g.size cut h m low r.2.2 paid
  refine ⟨⟨0,Nat.zero_lt_succ _⟩,fun _ => ?_⟩
  rw [menu,ite_eq_right h]
  exact flat_covers _ (all_of_loss cut (debt g l)) paid


end
end NewtonI.Retry
