import NewtonI.Retry.Twig
import CoulombR3.Section3.SpeedTerminal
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
  {err C₀ a C D G c : ℝ} {h₀ : 0 < err} {ch : FixedChoice bg err h₀}
  {n k Mp g : ℕ} {H : Full A.n} {p : PinLedger.Plan H} {q : Branch H}
   {t₀ : H.verts → ℝ}
   {o : Orientation q} {use : Set (Ed q)}
open Pair hiding power
open Weights Passage NewtonI.Plain
open scoped NewtonI.Descent
variable {e : Edge A.n} {i : Ed q}
  {X : Sample A.n → Trial A} {E : Set (Sample A.n)} {δ : ℝ} 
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


open Specification (twig closed shrink twig_dist twig_parent twig_child shrink_matches replant_at)

variable {J₁ : H.coe.Subgraph} {tree : q.tree.IsTree} {sub : (twig q J₁).IsTree}
    {root i₀ i₁ i₂ : J₁.verts} {G₁ : SimpleGraph J₁.verts}
    {p₀ : H.verts → RoughPin} {p₃ : J₁.verts → RoughPin} {z₀ : PhasePoint}
    {L₀ : RoughSpatialField} {σ : Finset (Ed q)} {B : Kit}

def ordinary (sub : (twig q J₁).IsTree) (x : J₁.verts) (G₁ : SimpleGraph J₁.verts)
    (y w : J₁.verts) :=
  ∃ h : 0 < (twig q J₁).dist x y, treeParent (twig q J₁) sub x y h = w ∧ ¬G₁.Adj w y

lemma drive_update (e : ordinary sub root G₁ i₀ i₁) (pin₁ : RoughPin) :
    drive B sub root G₁ (update p₃ i₀ pin₁) = drive B sub root G₁ p₃ := by
  apply (roughIncident_inputs (twig q J₁) sub root G₁ (fun _ => B.U.force)
    (a:=-B.Tbar) (b:=B.T) (fun _ p => (B.U.force_int p).integrableOn)
    (fun _ => B.U.force_meas)).1
  intro y h adj
  refine update_of_ne ?_ _ _
  rintro rfl
  obtain ⟨_,rfl,no⟩ := e
  exact no adj
def restart (B : Kit) (L : RoughSpatialField) (γ : RoughVertexForces J₁.verts (-B.Tbar) B.T)
    (root : J₁.verts) (s : ℝ) (z : PhasePoint) :=
  (L.flow (rootTime B s).property (γ.integrable root)).atPhase z 0

lemma restart_pin (L : RoughSpatialField)
    (cl : closed J₁ σ) (m : TreeVolume.Matches (flags σ)) (t : ∀ y, p₃ y = p₀ y.val)
    {s : ℝ} (hs : s ∈ B.interval) (z : PhasePoint) :
    restart B L (drive B sub root (shrink J₁ σ) p₃) root s z =
    reset B tree root.val σ L p₀ hs z := by
  have e := restart_eq L ((drive B sub root (shrink J₁ σ) p₃).integrable root)
    ((pulses B tree root.val σ p₀).integrable root.val) (drive_eq cl m t root) s z
  refine e.trans ?_
  rw [show rootTime B s = ⟨s,hs⟩ from projIcc_of_mem _ hs]
  rfl
end
end NewtonI.Retry
