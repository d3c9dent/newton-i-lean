import NewtonI.Speed.Drift
import NewtonI.Seed.Clock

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
  {l : List (Replay.Move H.verts)} {t₀ : H.verts → ℝ}
  {v : TreeVolume.Times q} {o : Orientation q} {use : Set (Ed q)}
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
open Specification (inner replant replant_at twig)
open Restoration (castPin)
open VelocityTest (points)
abbrev height (t : Pass bg h₀ H) (y : t.J.verts) := (twig t.q t.J).dist t.entry y
abbrev prev (t : Pass bg h₀ H) (y : t.J.verts) (h : 0 < height t y) :=
  treeParent (twig t.q t.J) t.twigs t.entry y h

abbrev pins (t : Pass bg h₀ H) (z : TreeVolume.Config (Ed t.q)) :=
  (VelocityTest.frame t (focus t.J z)).1

def epoch (tm : Timer t) (b : t.J.verts → RoughPin) :=
  dial tm (extendIn (q:=t.q) (J:=t.J) fun j => b (place t j).val)

lemma pins_at (t : Pass bg h₀ H) {u : t.J.verts} (z : TreeVolume.Config (Ed t.q)) (j : Ed t.q)
    (e : t.turn.child j = u.val) : pins t z u = z.1 j := by
  refine (replant_at (root:=t.entry) t.held t.away z.1 u).trans ?_
  rw [←e]
  exact plant_at t.tree t.away _ _

lemma epoch_eq (tm : Timer t) (z : TreeVolume.Config (Ed t.q)) :
    epoch tm (pins t z) = dial tm z.1 := by
  unfold epoch
  rw [dial_eq]
  apply Seed.same_gauge t.lock t.sound t.sub t.stay t.isRoot tm.same
  funext j
  simp only [Specification.inner,extendIn,dite_eq_left j.property]
  exact (replant_at (root:=t.entry) t.held t.away z.1 (place t j).val).trans
    (plant_at t.tree t.away z.1 j.val)

lemma epoch_same (tm : Timer t) {b b' : t.J.verts → RoughPin}
    (e : ∀ i, (b i).1 = (b' i).1) : epoch tm b = epoch tm b' := by
  unfold epoch
  rw [dial_eq]
  apply Seed.same_times t.lock t.sound t.sub t.stay t.isRoot tm.same
  intro j hj
  have h : Specification.localEdge t.q t.J j := hj
  simp only [observedTimes,extendIn,dite_eq_left h,e]

def Clear (t : Pass bg h₀ H) := ∀ j : Core t.q t.J, j.val ∉ tags t

structure Observed (P : Trial A) (W : ℝ) (tm : Timer t)
    (b : t.J.verts → RoughPin) (z : PhasePoint) : Prop where
  born : epoch tm b ∈ P.P.J
  start : z = P.P.z (epoch tm b) (code t t.entry)
  time : ∀ y, 0 < height t y → max (b y).1 0 ∈ P.P.J
  back : ∀ y, 0 < height t y → -(2*A.M) ≤ (b y).1
  pin : ∀ y (h : 0 < height t y),
    ‖(b y).2 - Restore.segment P (code t y) (code t (prev t y h)) (b y).1‖ ≤ 2*W

lemma observed (pic : Picture P ch Mp C₀ C a t d r tm z)
    (clear : Clear t) (pr : rad H (rate bg t.cut) ≤ W) :
    Observed P W tm (pins t z) z.2 := by
  have a := pic.seen.ready
  have p : 0 < rad H (rate bg t.cut) := Real.rpow_pos_of_pos P.nn _
  constructor
  · rw [epoch_eq]
    exact ⟨le_max_right ..,((a.fits a) t.origin).trans (min_le_left ..)⟩
  · rw [epoch_eq]
    exact pic.seen.eq.root
  · intro y h
    obtain ⟨j,e,_⟩ := points t y h
    rw [pins_at t z _ e]
    exact edge_clock (frame t) a j.val
  · intro y h
    obtain ⟨j,e,_⟩ := points t y h
    rw [pins_at t z _ e]
    have k := Restore.back_of_ready a (TreeVolume.label t.q j.val) (embed_mem_edgeSet (edgeSet_mono (frame t).within j.val.property))
    rw [Tree.pad_at] at k
    exact k
  intro y h
  obtain ⟨j,e,f⟩ := points t y h
  rw [pins_at t z _ e]
  have i : ‖(observedData z.1 z.2).1 j.val -
      Tree.actual t.turn (observedTimes z.1) P j.val‖ ≤ 2*W := by
    by_cases l : lost t.q j.val
    · exact (cell_near p (pic.seen.eq.free j.val l)).trans (by gcongr)
    have no : j.val.val ∉ t.q.order.R.edgeSet :=
      fun h => clear j (pair_tagged pic.reg.script pic.us.toPrefixOK pic.reg.dist h)
    rw [pic.seen.eq.kept _ (not_not.mp l),pinData,ite_eq_right (fun s => no s.1),sub_self,norm_zero]
    exact mul_nonneg (by norm_num) (p.le.trans pr)
  rw [Tree.actual,e,f] at i
  exact i


end
end NewtonI.Speed


