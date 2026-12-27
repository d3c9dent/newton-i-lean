import NewtonI.Retry.Total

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
variable {menu : Menu A bg h₀ k}
variable {f₁ : Edge A.n} {R : ℝ}
variable {j₀ : ℕ}
open Specification (closed shrink twig_dist twig_parent twig_child shrink_matches)
variable {L : RoughSpatialField} {kit : Kit} {graph : SimpleGraph t.J.verts}
  {data : RoughFieldData kit.Tbar kit.T} {marks : Finset (Ed t.q)}

structure Extra (ch : FixedChoice bg err h₀) (C₀ a : ℝ) (n : ℕ) : Prop where
  ready : Fine ch a n
  fee : due ch a C₀ ≤ power n (seedTau bg)
  short : step n ≤ lag n
  reach : 1 + max 1 (2*bg.M) ≤ (n:ℝ)^(1/10:ℝ)
  enough : (288:ℝ) ≤ (n:ℝ)^(d2 bg/4)
  small : Real.log n ≤ (n:ℝ)^((testParams bg).a/2)

lemma price (w : Venue X E ch Mp C₀ C a) (f : Extra ch C₀ a A.n)
    (o : ordinary t.twigs t.entry graph u v) (d : Badge A t) :
    Whole X ch Mp C₀ C a t d (bid b₀ t graph u v) := by
  obtain ⟨s,eq,⟨i⟩⟩ := w.stage
  have env := i.stage w.cal w.matched eq
  apply PricedOn.whole
  apply flat_priced (x:=purchase bg) w.cal f.ready w.matched (start t) _ (fun _ => rfl)
  intro Q sheet S ne ms l
  obtain ⟨y,hy⟩ := ne
  obtain ⟨P,z,⟨cut,_⟩,p,_⟩ := evidence (l y hy)
  have size := p.guard.2.2.2
  have inside (y) (hy : y ∈ S) : y.2 ∈ box bg h₀ C₀ A.n := by
    obtain ⟨P,z,_,k,rfl⟩ := evidence (l _ hy)
    exact k.root w.cal w.matched
  have vis : Meets i.kit s.toRoughFieldData.field (start t) graph u v S := by
    intro y hy
    obtain ⟨P,z,⟨_,m,e,h,g⟩,k,rfl⟩ := evidence (l _ hy)
    obtain ⟨marks,a⟩ := getMarks P t.turn
    obtain rfl := same_eq m a
    exact ⟨z,capture env a k f.reach f.enough o h g,rfl⟩
  have n : 0 < (A.n:ℝ) := Q.nn
  refine (mul_le_mul_left ((total sheet rfl rfl f.short size ms inside o vis).trans
    (mul_le_mul_left f.fee _)) _).trans ?_
  rw [←power_plus n,←power_plus n]
  exact power_le Q.one (net t cut)


end
end NewtonI.Retry
