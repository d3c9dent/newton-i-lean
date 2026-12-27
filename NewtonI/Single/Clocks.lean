import NewtonI.Single.Product

open Filter Set Function MeasureTheory Metric SimpleGraph
open scoped ENNReal NNReal Interval Topology Sym2 Classical
open CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section3
namespace NewtonI.Coarse.Single
noncomputable section
set_option maxHeartbeats 2100000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 6600
set_option synthInstance.maxHeartbeats 95000
open TreeVolume CoulombR3.Section3.Coordinates CoulombR3.Section3.Coordinates.Range
open Reduction.Blocks Replay
attribute [local instance high] Replay.liveEq
open NewtonI.Single

variable {n : ℕ} {H : Full n} {q : Branch H} {x y z : H.verts}
  {o : Orientation q} {v : Times q} {use : Set (Ed q)}
  {σ : Finset (Ed q)} {tree : q.tree.IsTree} {away : Away o x}
  {p : H.verts → RoughPin} {L : RoughSpatialField} {z₃ : PhasePoint}
  {a₁ b₁ y₁ y₂ : H.verts}
  {ask short : H.verts → H.verts → Prop}
  {μ : H.verts → Measure RoughPin} {ν : Ed q → Measure RoughPin}
  {M₀ r₀ : ℕ} {free : H.verts → Prop}
variable {B : Kit}

variable {data : RoughFieldData B.Tbar B.T}
  {c : Certified B data n} {j : Desk q x}
  {E : Set (H.verts → RoughPin)} {f : {v // ¬free v} → RoughPin}
  {v₁ v₂ v₃ : H.verts} {K : ℝ≥0∞}

def window (v w : H.verts) :=
  {p : H.verts → RoughPin | |(p v).1 - (p w).1| ≤ roughDelta n}

lemma sheet {m : Measure RoughPin} (h : Control B.Tbar B.T B.R B.M B.D m) :
    ∃ ρ₀ : Measure R3, IsProbabilityMeasure ρ₀ ∧
      m ≤ ENNReal.ofReal B.D • (volume.prod (ρ₀.prod (roughPinVelocityLaw B.R))) := by
  obtain ⟨ρ,i,v⟩ := h.dom
  haveI : IsFiniteMeasure (roughPinVelocityLaw B.R) :=
    ⟨(roughPinVelocityLaw_total B.radius).trans_lt ENNReal.ofReal_lt_top⟩
  refine ⟨ρ,i,v.trans ?_⟩
  have s : FreePin.ref B.Tbar B.T B.R ρ ≤ volume.prod (ρ.prod (roughPinVelocityLaw B.R)) :=
    Measure.prod_mono Measure.restrict_le_self le_rfl
  exact fun U => mul_le_mul' le_rfl (s U)

lemma clock_fee (c : Certified B data n) (tree : q.tree.IsTree)
    (law : ProductLaw B x μ) (fv : free v₁) (ne : v₁ ≠ x) (d : v₂ ≠ v₁) :
    charge μ f (window v₁ v₂) ≤ toll B q := by
  have m : MeasurableSet (window v₁ v₂) := measurableSet_le
    (((measurable_pi_apply v₁).fst.sub (measurable_pi_apply v₂).fst).abs) measurable_const
  refine charge_one tree law ⟨v₁,fv⟩ m (fun p => ?_)
  obtain ⟨ρ,i,a⟩ := sheet (law.pins v₁ ne)
  let z := (p v₂).1
  let δ := roughDelta n
  have t := roughPin_time_window (a:=z-δ) (b:=z+δ) B.radius a
  rw [show z+δ-(z-δ) = 2*δ by ring] at t
  refine (measure_mono ?_).trans (t.trans (time_fee c))
  intro u h
  change |(update p v₁ u v₁).1 - (update p v₁ u v₂).1| ≤ δ at h
  rw [update_self,update_of_ne d,abs_le] at h
  change u.1 ∈ Icc ((p v₂).1-δ) ((p v₂).1+δ)
  constructor <;> linarith only [h.1,h.2]

def Plain (j : Desk q x) (v : H.verts) :=
  v ≠ x ∧ ∀ hv, ¬(flags j.marks).Adj (treeParent q.tree j.tree x v hv) v

lemma Plain.static (h : Plain j v₁) (B : Kit) (p : H.verts → RoughPin) (r : RoughPin) :
    pulses B j.tree x j.marks (update p v₁ r) = pulses B j.tree x j.marks p := by
  apply (roughIncident_inputs q.tree j.tree x (flags j.marks) (fun _ => B.U.force)
    (a:=-B.Tbar) (b:=B.T) (fun _ p => (B.U.force_int p).integrableOn)
    (fun _ => B.U.force_meas)).1
  intro y hy b
  exact update_of_ne (show y ≠ v₁ by rintro rfl;exact h.2 _ b) _ _

end
end NewtonI.Coarse.Single

