import NewtonI.Retry.Fix
import NewtonI.Retry.Terminal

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

def unit (kit : Kit) := 8 * (257*unitBallVolumeR3) * ((2+2*kit.C)/(14/15))^2
def cost (kit : Kit) (N : ℝ) := ENNReal.ofReal (unit kit * (step N / lag N))

lemma point_charge (sheet : Sheet Q ch Mp C₀ kit.Tbar t)
    (time : kit.T = bg.T)
    (ms : MeasurableSet S) (z₀ : PhasePoint)
    (step_le : step A.n ≤ lag A.n)
    (c : Clear t) (o : ordinary t.twigs t.entry graph u v)
    (slot : (place t j).val = u) (h : Meets kit data.field tm graph u v S)
    (g : PinsIn t.q t.J) :
    law Q ch kit.Tbar t j {p | (update g j p,z₀) ∈ S} ≤
      power A.n (300*nu bg) * ENNReal.ofReal (kit.T + kit.Tbar) * cost kit A.n := by
  have e := o
  obtain ⟨hu,p,_⟩ := e
  have fix := rough_child_not_ancestor_of_parent _ t.twigs t.entry u hu
  rw [p] at fix
  obtain ⟨m₀,i,w⟩ := (sheet.control j.val).dom
  have tt : A.T = kit.T := sheet.m.2.1.trans time.symm
  change _ ≤ _ • ((volume.restrict (Icc (-kit.Tbar) A.T)).prod _) at w
  rw [tt] at w
  let b := bag t g
  have hs : 0 < step A.n := mul_pos (by norm_num) (allowance_pos Q.nn)
  have show_path (p : RoughPin) (a : (update g j p,z₀) ∈ S) :
      Again kit data.field tm graph u v (update b u p) z₀ := by
    obtain ⟨z,y,l⟩ := h _ a
    rwa [←bag_update slot g p l,←(show z.2 = z₀ from congrArg Prod.snd l)]
  refine (terminal_clock _ t.twigs t.entry data.short (drive kit t.twigs t.entry graph b)
    kit.zero (anchor kit data.field tm graph u b z₀) b hu fix
    (zero_lt_one.trans_le (ceilingR_one sheet.sound)) hs step_le kit.pos.le
    _ m₀ w ?_ ?_ ?_).trans
      (mul_le_mul_left (mul_le_mul_left (ENNReal.ofReal_le_ofReal (sheet.density (c j))) _) _)
  · have m : MeasurableSet {b | (b,z₀) ∈ S} := (measurable_id.prodMk measurable_const) ms
    apply MeasurableSet.preimage m
    apply Measurable.of_eval
    intro i
    by_cases d : i = j
    · simp [d]; exact measurable_id
    simp only [update_of_ne d]; exact measurable_const
  · intro p hp s hs
    have k := (show_path p hp).speed
    have x := k u s hs
    have y := k v s hs
    rw [path_update o] at x y
    exact ⟨x,y⟩
  · intro p hp
    obtain ⟨s,hs,d,r⟩ := (show_path p hp).touch
    rw [update_self] at d
    rw [path_update o,path_update o] at r
    exact ⟨s,hs,d,r⟩


end
end NewtonI.Retry
