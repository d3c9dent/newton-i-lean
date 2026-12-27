import NewtonI.Retry.Path
import NewtonI.Seed.Whole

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

def toll (bg : Background) := (testParams bg).a + negativeAllowance bg
def heavy (bg : Background) := 1-3*(testParams bg).sigma
def purchase (bg : Background) := toll bg - heavy bg

lemma reserves (bg : Background) : nu bg ≤ 1/10^14 ∧
    (testParams bg).sigma ≤ 1/10^10 ∧ (testParams bg).a ≤ 1/10^14 := by
  rw [test_a]
  have b := lam_small bg
  norm_num at b
  change lam bg/(2*10^8) ≤ _ ∧ lam bg/100 ≤ _ ∧ _
  constructor <;> [skip;constructor] <;> linarith only [b,lam_pos bg]

lemma toll_small (bg : Background) : toll bg ≤ alpha0 := by
  unfold toll
  norm_num [alpha0,beta0,gamma0]
  linarith only [(reserves bg).1,(reserves bg).2.2,Speed.neg_le bg]

lemma peak (bg : Background) : 7/10 < heavy bg := by
  unfold heavy;linarith only [(reserves bg).2.1]

lemma balance (t : Pass bg h₀ H) (k : t.cut = none) :
    purchase bg ≤ target t + d0/10 := by
  unfold purchase toll heavy target
  have d : d0 = 1/10^5 := by norm_num [d0]
  linarith only [d,(reserves bg).1,(reserves bg).2.1,(reserves bg).2.2,Speed.neg_le bg,
    tau_nu bg,cost_gap t k]

lemma rebate (t : Pass bg h₀ H) (k : t.cut = none) :
    13*nu bg*(Gcut bg:ℝ)-roughD0*1+purchase bg ≤
      -Specification.save (level t) + target t := by
  have z := (Count.rank_scales bg (err:=1) one_pos).2.2.2.1
  have h : 0 ≤ (Gcut bg:ℝ) * (zeta bg + 24 * lam bg) := by
    unfold zeta; have := lam_pos bg; positivity
  have e : roughD0 = d0 := rfl
  have y : 0 < d0 := by norm_num [d0]
  unfold Specification.save
  split <;> linarith only [z,h,e,y,balance t k]

lemma net (t : Pass bg h₀ H) (k : t.cut = none) :
    seedTau bg + (3*dg bg err/2 - 1/20) + purchase bg ≤ target t := by
  have d : d0 = 1/10^5 := by norm_num [d0]
  linarith only [balance t k,d,tau_nu bg,(reserves bg).1,dg_small bg h₀,eps_small bg h₀]


end
end NewtonI.Retry
