import CoulombR3.Section3.AnchorPayment
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff Interval
namespace CoulombR3.Section3.Anchor
open Section1 Section2 SimpleGraph Section2.Sync FirstEquality Specification VelocityTest Spread
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 420000
set_option synthInstance.maxHeartbeats 80000
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] {G D : SimpleGraph V} {m k n : ℕ} {N M ζ x : ℝ} {w : Sym2 V → ℝ}

open Section2.Particles Diagonal Orbit Coordinates PinMoment Coordinates.Range Reduction.Blocks
open Coordinates.Replay Repeat Reduction TreeVolume Restoration TreeVolume.Kick
variable {P : GroupSystem n} {H : Full n} {B : ExtendedBackground}
  {A b₀ bM d Z D₀ ε η θ C : ℝ} {r : Coordinates.Range} {U : Pins.Calibration}
  {i j b l M₀ : ℕ} {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {K : ℝ≥0∞}
  {q : Branch H} {J : H.coe.Subgraph} {a : Route r H} {p₁ : Seat a}
  {tree : G.IsTree} {o : V} {ν : V → Measure RoughPin}
  {L : RoughSpatialField} {data : RoughFieldData B.Tbar B.T}
  {R M' W s t S : ℝ} {z z' : PhasePoint}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine Coordinates.Range.g

variable {u₀ v₀ : a.J.verts} {t₀ : Pins.Times n} {z₂ : Phases (Ed a.q) × PhasePoint}
  {time₀ : TreeVolume.Times a.q} {Y : Full n} {G₀ : ℝ}


variable {a₀ ρ ρ₀ t₁ t₂ c₀ : ℝ} {f : R3 → R3}

variable {I₀ D₀' : Full n} {e f : LocalEdge P} {G₁ : PulseProfile P e.left e.right}
    {x : Pair} {mode : Bool} {j₀ j₁ : Core a.q a.J}
variable (num : Numbers r θ η) (vc : a.Compatible B U A ε D₀ Z b₀ k hn hc)
    (g : Grown r B A b₀ η k (labels hn hc) I₀ (a.J.map H.hom))
    (panel : Panel r B U bM ε d Z D₀ A C k b n data)
    (l₀ : p₁.Lives B U bM d Z A k b hn hc t₀)
    (rel : p₁.RelationAt P (project a.q t₀) z₂)

namespace Mount
variable (h : Mount a) (att : h.Attached e)
    (u : Only B A hn hc (a.J.map H.hom) e)

variable {y : Input h.slot} {test : Input h.slot → ℝ≥0∞} {mt : Measurable test}

variable (pn : 1 ≤ (n:ℝ)) (bm : 0 ≤ bM) (low : (n:ℝ)^(-(1/3:ℝ)) ≤ M)

def measureOf (a : Route r H) (B : ExtendedBackground) (U : Pins.Calibration) (A : ℝ)
    (j : Core a.q a.J) :=
  laws r B U A a.q a.mode a.F ∅ j.val

def remainder (B : ExtendedBackground) (U : Pins.Calibration) (A : ℝ) :=
  rest (measureOf a B U A) h.slot

def costed (B : ExtendedBackground) (U : Pins.Calibration) (A : ℝ) (K : ℝ≥0∞)
    (test : Input h.slot → ℝ≥0∞) :=
  ∀ j x, (∫⁻ p, test (j,x,p) ∂h.remainder B U A) ≤ K

lemma paid_slow (s₁ : h.slow) :
    measureOf a B U A h.slot = volume.withDensity (slowMeasure r B U n) := by
  obtain ⟨i,y,no⟩ := a.kept _ s₁
  have t : ¬lost a.q h.slot.val := by rw [←label_injective _ y]; exact no
  have b : tagged a.F a.q h.slot.val := s₁
  simp [measureOf,laws,pinLaw,TreeVolume.tariff,t,b]

lemma ordinary (law : UniformFees r B U A n) (j : Core a.q a.J)
    (m : ¬tagged a.F a.q j.val) :
    TreeVolume.Control B.Tbar B.T (extent r B) (ceiling r B A)
      (TreeVolume.constant r B A * Real.log n ^ 3) (measureOf a B U A j) := by
  simpa [measureOf,net,rebate,discounted,m] using law a.q a.mode a.F ∅ j.val

include pn bm low
theorem lemma_3_21_anchorvolume (law : UniformFees r B U A n)
    (pay : h.costed B U A K test) (mt : Measurable test) :
    (∫⁻ p, h.bill B U bM L l M test mt p ∂(Seat.zero a).pins B U A) ≤
      invoice r B U bM A l n h.mark M K := by
  let ν' := measureOf a B U A
  have p := zero_lt_one.trans_le pn
  let _ : ∀ j, IsFiniteMeasure (ν' j) := fun j =>
    laws_fin law p a.q a.mode a.F ∅ j.val
  change (∫⁻ p, _ ∂((Measure.pi ν').prod volume)) ≤ _
  unfold bill mark
  by_cases z : h.slow
  · rw [ite_eq_left z,decide_eq_true z]
    exact (Model.slowBill_cost (h.model B U L true test mt) (ν₁:=ν') (K:=K) (h.paid_slow z) pay _ _ _ _).trans
      (slow_payment pn bm low)
  rw [ite_eq_right z,decide_eq_false z]
  have mp := (Real.rpow_pos_of_pos p _).trans_le low
  have m := Model.velocity_cost (ordinary law h.slot z) (extent_pos ..)
    (mul_pos (width_pos r B U) mp)
  exact (Model.fastBill_cost h.toFrame (h.model B U L false test mt) (ν₁:=ν') (K:=K) m pay _ _ _).trans (fast_payment pn bm low)
end Mount

end
end CoulombR3.Section3.Anchor
