import CoulombR3.Section3.ConfirmProjection
open Set MeasureTheory Function Filter
open scoped Classical Topology NNReal ENNReal ContDiff Interval
namespace CoulombR3.Section3.TwoChords
open Section1 Section2 SimpleGraph Section2.Sync TreeVolume
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 80000
variable {B : ExtendedBackground} {L : RoughSpatialField} {data : RoughFieldData B.Tbar B.T}
open Section2.Particles Diagonal Orbit TreeVolume.Kick FirstEquality Specification
open PinMoment
open Spread VelocityTest Anchor Reduction Coordinates

variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] {G D : SimpleGraph V} {m k n : ℕ} {N M ζ x : ℝ} {w : Sym2 V → ℝ}

open Section2.Particles Diagonal Orbit Coordinates PinMoment Coordinates.Range Reduction.Blocks
open Coordinates.Replay Repeat Reduction TreeVolume Restoration TreeVolume.Kick
variable {P : GroupSystem n} {H : Full n} {B : ExtendedBackground}
  {A b₀ bM d Z D₀ ε η θ C : ℝ} {r : Coordinates.Range} {U : Pins.Calibration}
  {i j b l M₀ : ℕ} {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {K : ℝ≥0∞}
  {q : Branch H} {J : H.coe.Subgraph} {a : Route r H} {p₁ : Seat a}
  {tree : G.IsTree} {o u v y : V} {ν : V → Measure RoughPin}
  {L : RoughSpatialField} {data : RoughFieldData B.Tbar B.T}
  {R M' W s t S : ℝ} {z z' : PhasePoint}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine Coordinates.Range.g

variable {u₀ v₀ : a.J.verts} {t₀ : Pins.Times n} {z₂ : Phases (Ed a.q) × PhasePoint}
  {time₀ : TreeVolume.Times a.q} {Y : Full n} {G₀ : ℝ}

variable {pair : a.J.verts × a.J.verts} (vc : a.Compatible B U A ε D₀ Z b₀ k hn hc)

variable (s₀ : Sample n (minR r B) (sizeR r B) B.T B.Tbar A) (bd : TreeVolume.Bounded r B A n)
    {τ u₁ J₂ F Y₁ : ℝ}


open Residence
namespace Paper

variable {α β γ : ℝ≥0∞} {μ Q : ℝ} {e : LocalEdge P}
  {T : Set (Pins.Times n)} {ρ : I → RoughPin → ℝ≥0∞}
  {w₂ : Fin 2 → a.J.verts × a.J.verts} {Z₀ : a.J.verts → PhasePoint}

abbrev Choices (a : Route r H) := Fin 2 → a.J.verts × a.J.verts

structure Channels (a : Route r H) (w : Choices a) : Prop where
  good : ∀ i, loose a (w i)
  different : Injective (side a ∘ w)

def ticks (a : Route r H) (w : Choices a) (t : Pins.Times n) (j : Fin 2) :=
  t (side a (w j))
def joint (a : Route r H) (B : ExtendedBackground) (A : ℝ) (hn : 3 ≤ n)
    (hc : P.cls = fun _ => 0) (w : Choices a) (u : Fin 2 → ℝ) :=
  ∏ j, timeCharge a B A hn hc (w j) (u j)

lemma joint_m : Measurable (joint a B A hn hc w₂) := measurable_tensor (fun _ => timeCharge_m)

include vc in
lemma time_fin (ap : 0 < A) (u : ℝ) :
    timeCharge a B A hn hc pair u ≠ ⊤ :=
  ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr (clocks_pos vc.1 ap _)) (TreeVolume.density_fin B A _ _ _ _)

include vc in
theorem two_law (ap : 0 < A) (h : Channels a w₂) (v : TreeVolume.Times a.q) :
    (probabilities a.q (FirstEquality.clocks B A hn hc)).map
      (fun x => ticks a w₂ (Specification.stitch a.q (v,x))) =
      volume.withDensity (joint a B A hn hc w₂) := by
  have fin := clocks_finite vc.1
  let μ₀ := FirstEquality.clocks B A hn hc
  let ν := fun j : Rest (label a.q) => Pins.along H μ₀ j.val
  have pn (j : Rest (label a.q)) : ν j univ ≠ 0 := by
    by_cases z : j.val ∈ H.edgeSet
    · simpa [ν,μ₀,Pins.along,z] using clocks_pos vc.1 ap j.val
    simp [ν,Pins.along,z]
  have f₂ : ∀ j, IsProbabilityMeasure (probability (ν j)) := fun j => normalized (pn j)
  let i : Fin 2 → Rest (label a.q) := fun j => ⟨side a (w₂ j),(h.good j).out⟩
  have inj : Injective i := fun _ _ g => h.different (congrArg Subtype.val g)
  have e : (fun x => ticks a w₂ (Specification.stitch a.q (v,x))) =
      (fun x j => x (i j)) := by
    funext x j
    unfold ticks Specification.stitch
    rw [dite_eq_right (h.good j).out]
  rw [e]
  refine marginal (fun j => probability (ν j)) inj
    (d:=fun j => timeCharge a B A hn hc (w₂ j)) (fun _ => timeCharge_m)
    (fun _ => time_fin vc ap) ?_
  intro j
  rw [← conditional vc (h.good j)]
  simp [ν,i,Pins.along,(h.good j).mem,μ₀]

end Paper

end
end CoulombR3.Section3.TwoChords
