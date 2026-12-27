import NewtonI.Speed.Paper
import CoulombR3.Section3.SeedTrajectory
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

def drive (B : Kit) (sub : (twig q J₁).IsTree)
    (root : J₁.verts) (G₁ : SimpleGraph J₁.verts) :=
  roughIncident (twig q J₁) sub root G₁ (fun _ => B.U.force)
    (a:=-B.Tbar) (b:=B.T) (fun _ p => (B.U.force_int p).integrableOn)

lemma drive_eq (cl : closed J₁ σ) (m : TreeVolume.Matches (flags σ))
    (t : ∀ y, p₃ y = p₀ y.val) (y : J₁.verts) :
    (drive B sub root (shrink J₁ σ) p₃).force y =
      (pulses B tree root.val σ p₀).force y.val := by
  by_cases e : ∃ i, roughChild q.tree tree root.val (flags σ) y.val i
  · obtain ⟨i,h⟩ := e
    let j : J₁.verts := ⟨i,cl y.val y.2 i h.choose_spec.2⟩
    have a := roughIncident_signs q.tree tree root.val (flags σ) (fun _ => B.U.force)
      (a:=-B.Tbar) (b:=B.T) (fun _ p => (B.U.force_int p).integrableOn) (fun l u => m l u) p₀ h
    have b := roughIncident_signs (twig q J₁) sub root (shrink J₁ σ) (fun _ => B.U.force)
      (a:=-B.Tbar) (b:=B.T) (fun _ p => (B.U.force_int p).integrableOn)
      (fun l u => shrink_matches J₁ m l u) p₃ ((twig_child (i₁:=j) (sub:=sub)).mpr h)
    exact b.1.trans ((congrArg (fun v => -B.U.force v) (t j)).trans a.1.symm)
  have v : ¬∃ i, roughChild (twig q J₁) sub root (shrink J₁ σ) y i :=
    fun ⟨i,h⟩ => e ⟨_,twig_child.mp h⟩
  have r₁ : (∃ i, roughChild (twig q J₁) sub root (shrink J₁ σ) i y) ↔
      ∃ i, roughChild q.tree tree root.val (flags σ) i y.val := by
    constructor
    · exact fun ⟨i,h⟩ => ⟨_,twig_child.mp h⟩
    rintro ⟨i,h⟩
    exact ⟨⟨i,cl _ y.2 _ h.choose_spec.2.symm⟩,twig_child.mpr h⟩
  simp only [drive,pulses,roughIncident,dite_eq_right v,dite_eq_right e,r₁,t]

lemma twig_frozen (cl : closed J₁ σ) (m : TreeVolume.Matches (flags σ))
    (t : ∀ y, p₃ y = p₀ y.val) (x y : J₁.verts) :
    (drive B sub root (shrink J₁ σ) p₃).pin (B.zero) x y (p₃ y) =
      (pulses B tree root.val σ p₀).pin (B.zero) x.val y.val (p₀ y.val) := by
  rw [t]
  dsimp only [RoughVertexForces.pin]
  congr 1 <;> apply drive_eq cl m t

lemma twig_phase (cl : closed J₁ σ) (m : TreeVolume.Matches (flags σ))
    (t : ∀ y, p₃ y = p₀ y.val) (y : J₁.verts) :
    (roughArrayForest (twig q J₁) sub root (drive B sub root (shrink J₁ σ) p₃) (B.zero) ∅ p₃).vertexPhase
      L₀ (B.zero) (fun _ => z₀) y =
    (roughArrayForest q.tree tree root.val (pulses B tree root.val σ p₀) (B.zero) ∅ p₀).vertexPhase
      L₀ (B.zero) (fun _ => z₀) y.val := by
  rw [RoughRootedForest.vertexPhase_parent,RoughRootedForest.vertexPhase_parent]
  by_cases h : 0 < (twig q J₁).dist root y
  · have h' := h
    rw [twig_dist tree sub] at h'
    simp only [roughArrayForest,Finset.notMem_empty,ite_false,h,h',dite_true]
    rw [← twig_parent tree sub root y h h',twig_frozen (tree:=tree) cl m t]
    congr 1
    exact twig_phase cl m t _
  have h' := h
  rw [twig_dist tree sub] at h'
  simp only [roughArrayForest,Finset.notMem_empty,ite_false,h,h',dite_false]
termination_by (twig q J₁).dist root y
decreasing_by exact Nat.lt_of_succ_le (treeParent_spec _ sub _ _ h).2.le

lemma same_flow {u v : ℝ → R3} (L : RoughSpatialField)
    (hu : IntegrableOn u (B.interval)) (hv : IntegrableOn v (B.interval))
    (h : u = v) (s : ℝ) (z : PhasePoint) :
    (L.flow (B.zero) hu).atPhase z s = (L.flow (B.zero) hv).atPhase z s := by
  subst v; rfl

lemma twig_orbit (cl : closed J₁ σ) (m : TreeVolume.Matches (flags σ))
    (t : ∀ y, p₃ y = p₀ y.val) (y : J₁.verts) (u : ℝ) :
    roughOrbit (twig q J₁) sub root L₀ (drive B sub root (shrink J₁ σ))
        (B.zero) (fun _ => z₀) p₃ y u =
      roughOrbit q.tree tree root.val L₀ (pulses B tree root.val σ)
        (B.zero) (fun _ => z₀) p₀ y.val u := by
  unfold roughOrbit RoughRootedForest.vertexAt
  rw [twig_phase (tree:=tree) cl m t]
  exact same_flow _ _ _ (drive_eq cl m t y) _ _
end
end NewtonI.Retry
