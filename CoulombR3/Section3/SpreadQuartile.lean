import CoulombR3.Section3.SpreadExtract
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace CoulombR3.Section3.Spread
open Section1 Section2 SimpleGraph Section2.Sync FirstEquality Specification VelocityTest
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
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


variable {D₀' I₀ : Full n} {S₀ : Finset (Sym2 (Fin n))} {E : Finset (Sym2 J.verts)}
  {e₀ f₀ : Sym2 (Fin n)} {a₁ b₁ F : ℝ}
  {w₀ : Sym2 (Fin n) → ℝ} {q₀ : Sym2 (Fin n) → ℝ → ℝ}

variable {e : LocalEdge P} {Y₁ Y₂ : Set ℝ}
    (tab : Pins.Timetable P B U r.base A d bM)

def Funded (B : ExtendedBackground) (A : ℝ) (e : LocalEdge P) (Y : Set ℝ) :=
  MeasurableSet Y ∧ Pins.weight B A e / 20 ≤ (Pins.lawOf B A e).real Y

lemma qualify (law : Pins.ActualLaw B A e) (x y : ℝ)
    (h : x ∈ Icc 0 1) (i : y ∈ Icc 0 1) (wide : 1/20 ≤ y-x) :
    Funded B A e (Pins.core B A e x y) := by
  refine ⟨measurableSet_Icc,?_⟩
  let _ := law.finite
  let q := edgeQ e B.T B.Tbar A P.t₁
  have sub : Iic (q y) ⊆ Iic (q x) ∪ Pins.core B A e x y := by
    intro u hu
    by_cases b : u ≤ q x
    · exact .inl b
    exact .inr ⟨(not_le.mp b).le,hu⟩
  have r₁ := (measureReal_mono (μ:=Pins.lawOf B A e) sub).trans (measureReal_union_le _ _)
  have lo : (Pins.lawOf B A e).real (Iic (q x)) = x*Pins.weight B A e := law.full h
  have hi : (Pins.lawOf B A e).real (Iic (q y)) = y*Pins.weight B A e := law.full i
  rw [lo,hi] at r₁
  linarith [mul_le_mul_of_nonneg_right wide (show 0 ≤ Pins.weight B A e from measureReal_nonneg)]

structure Windows (B : ExtendedBackground) (A : ℝ) (hn : 3 ≤ n)
    (hc : P.cls = fun _ => 0) (S : Finset (Sym2 (Fin n))) where
  outer : Sym2 (Fin n)
  inner : Sym2 (Fin n)
  left : outer ∈ S
  right : inner ∈ S
  diff : outer ≠ inner
  first : Set ℝ
  second : Set ℝ
  funded : Funded B A (labels hn hc outer) first
  other : Funded B A (labels hn hc inner) second
  mid : second ⊆ Pins.mid B A (labels hn hc inner)
  gap : ∀ t ∈ first, ∀ u ∈ second,
    cycleSpan (qtime B A (labels hn hc)) S ⟨_,left⟩ / 3 ≤ |u-t|

end
end CoulombR3.Section3.Spread
