import NewtonI.Speed.Ask

open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal Sym2
namespace NewtonI.Speed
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

theorem price (cal : Calibrated ch Mp C₀ a A.n) (fine : Fine ch a A.n)
    (f : fixedFee ch a C₀ ≤ power A.n (seedTau bg))
    (m : Physical.Matches bg A A.n) (row : Row bg ρ h)
    (t : Pass bg h₀ H) (u v : t.J.verts) (M : ℝ) (d : Badge A t) :
    PricedOn X ch Mp C₀ C a t d (ask b₀ t u v M ρ h) := by
  apply flat_priced (x:=purchase bg M h) cal fine m (start t) _ (fun _ => rfl)
  intro Q sheet S ne ms l
  obtain ⟨y,hy⟩ := ne
  obtain ⟨P,z,⟨⟨cut,eq,dp,lo⟩,_⟩,pic,_⟩ := visible (l _ hy)
  have size := pic.guard.2.2.2
  have inside (y) (hy : y ∈ S) : y.2 ∈ box bg h₀ C₀ A.n := by
    obtain ⟨P,z,_,p,rfl⟩ := visible (l _ hy)
    exact p.root cal m
  have ord (c : Clear t) : Admits A (wide bg Q.N M ρ) (start t) u v S := by
    intro y hy
    obtain ⟨P,z,⟨_,k,e⟩,p,rfl⟩ := visible (l _ hy)
    have w := (row.implies lo).1
    refine ⟨P,z,⟨?_,observed p c ?_,0,P.P.zero,?_⟩,rfl⟩
    · intro i hi s hs
      exact (drift m cal p k w (eta_small bg |>.trans w) row.pos i hi s hs).trans
        (mul_le_mul_of_nonneg_left (wide_le Q _ _ _) (by norm_num))
    · exact ((primitive_width w row.pos P bg).2 (rate_band bg t.cut).2).trans (wide_le Q _ _ _)
    rw [P.P.regular.initial]
    exact e
  have p : 0 < (A.n:ℝ) := Q.nn
  refine (mul_le_mul_left ((sheet.total lo size ms inside dp eq ord).trans
    (mul_le_mul_left f _)) _).trans ?_
  rw [←power_plus p,←power_plus p]
  exact power_le Q.one (row.budget t cut M)


end
end NewtonI.Speed
