import NewtonI.Retry.Path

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

def anchor (kit : Kit) (L : RoughSpatialField) (tm : Timer t) (graph : SimpleGraph t.J.verts)
    (u : t.J.verts) (b : t.J.verts → RoughPin) (z : PhasePoint) (s : ℝ) (_ : t.J.verts) :=
  restart kit L (drive kit t.twigs t.entry graph b) t.entry (epoch tm (update b u (s,0,0))) z

lemma path_update (o : ordinary t.twigs t.entry graph u v) (p : RoughPin) (y : t.J.verts) (s : ℝ) :
    let γ := drive kit t.twigs t.entry graph b
    path kit L tm graph (update b u p) z₀ y s =
      (roughArrayForest (twig t.q t.J) t.twigs t.entry γ kit.zero ∅ (update b u p)).vertexAt
        L kit.zero (γ.integrable y) (anchor kit L tm graph u b z₀ p.1) y s := by
  have g : epoch tm (update b u p) = epoch tm (update b u (p.1,0,0)) := by
    apply epoch_same
    intro i
    by_cases e : i = u
    · subst i; simp
    simp only [update_of_ne e]
  unfold path roughOrbit
  dsimp only
  rw [g]
  exact congrArg (fun γ : RoughVertexForces t.J.verts (-kit.Tbar) kit.T =>
    (roughArrayForest (twig t.q t.J) t.twigs t.entry γ kit.zero ∅ (update b u p)).vertexAt
      L kit.zero (γ.integrable y) (fun _ => restart kit L γ t.entry (epoch tm (update b u (p.1,0,0))) z₀) y s)
      (drive_update (B:=kit) (p₃:=b) o p)

def bag (t : Pass bg h₀ H) (f : PinsIn t.q t.J) (y : t.J.verts) :=
  if m : y ≠ t.entry then f ((place t).symm ⟨y,m⟩) else 0

lemma bag_update (slot : (place t j).val = u) (g : PinsIn t.q t.J) (p : RoughPin)
    (eq : focus t.J z = (update g j p,z₀)) : pins t z = update (bag t g) u p := by
  funext i
  by_cases e : i=u
  · subst i
    rw [update_self,←slot,pin_place,eq]
    exact update_self ..
  rw [update_of_ne e]
  by_cases m : i = t.entry
  · subst i
    rw [pin_zero,bag,dif_neg (not_not.mpr rfl)]
  obtain ⟨k,rfl⟩ := recorded t i m
  have w : k ≠ j := by rintro rfl; exact e slot
  rw [pin_place,eq,bag,dif_pos m]
  simp only [update_of_ne w,Subtype.coe_eta,Equiv.symm_apply_apply]


end
end NewtonI.Retry

