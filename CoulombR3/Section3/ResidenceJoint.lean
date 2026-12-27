import CoulombR3.Section3.ResidencePair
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

variable {V : Type} [Fintype V] [DecidableEq V] {n k m l : ℕ}
    {i j z : Fin n} {P : GroupSystem n} {U : Pins.Calibration}
    {r : Coordinates.Range} {e : LocalEdge P}
    {s t t' p q Q H W a b A d C R J₀ K N M E T u v δ μ θ : ℝ}
    {X Y Z : ℝ → PhasePoint} {J : Set ℝ} {w : ℕ → ℝ} {α : ℝ≥0∞}
    {x₁ x₂ v₁ v₂ : R3}

namespace Residence

open Spread
variable {bM κ : ℝ} {f g : LocalEdge P}

variable {F : PulseProfile P e.left e.right}

open Anchor
variable (ok : Room r B U A μ n) (h : Facts r B U A P)

open VelocityTest Reduction
variable {b₀ η : ℝ} {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {I D : Full n}
    {S : Set (Fin n)} {o : Option (LocalEdge P)}

variable {D₀ : ℝ}

variable (buf : Buffer U K μ n) (light : ordinary B A μ e)
    (iso : Isolated U B e)

variable (hx : near B P i X E) (hy : near B P j Y E)
    (cx : Moves B X) (cy : Moves B Y) (ep : E ≤ P.N^(-(1/3:ℝ)))

variable (size : Sized r B U K C)

/-- Uniform constants and thresholds chosen before the component or any
completing witness. -/
structure Control (r : Coordinates.Range) (B : ExtendedBackground) (U : Pins.Calibration)
    (A K μ C : ℝ) (n : ℕ) : Prop where
  room : Room r B U A μ n
  sized : Sized r B U K C
  buf : Buffer U K μ n
  mp : 0 < μ
  ms : μ ≤ mu₀
  cut : (4*rawC B r)^2 * (n:ℝ)^(1-3*iota₀) ≤ (n:ℝ)^(1-iota₀/2)
  thick_le : thick μ n ≤ (n:ℝ)^(-(1/3:ℝ))

theorem control (cl : r.Clocks B U bM) (ap : 0 < A) (mp : 0 < μ) (ms : μ ≤ mu₀)
    (kp : 1 ≤ K) (cp : allowance r B U K ≤ C) :
    ∀ᶠ n : ℕ in atTop, Control r B U A K μ C n := by
  filter_upwards [room cl ap mp ms,buffer U kp mp ms,margin B r,eventually_ge_atTop 1]
    with n a b c d
  refine ⟨a,sized r B U kp cp,b,mp,ms,c,?_⟩
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast d)
    (by unfold mu₀ at ms;linarith)

lemma Control.field (v : Control r B U A K μ C n)
    (pr : r.Prefixes B A P) (edge : Boundary P B A μ S o)
    (apex : ∀ g, o = some g → μ = mu₁ ∧ Hinge B U g) : Field r B U P A μ S o :=
  ⟨v.room,v.room.basic _ pr,edge,v.ms,apex,v.cut⟩

lemma Control.cutoffs (v : Control r B U A K μ C n) :
    Cutoffs (thin μ n) (base μ n) (thick μ n) := by
  have n3 := v.room.n3
  have pn : 1 ≤ (n:ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have np := zero_lt_one.trans_le pn
  unfold thin base thick
  refine ⟨by positivity,by positivity,Real.rpow_le_rpow_of_exponent_le pn (by linarith [v.mp]),?_⟩
  rw [← Real.rpow_add np,←Real.rpow_mul_natCast np.le]
  exact le_of_eq (by congr 1;push_cast;ring)

end Residence

end
end CoulombR3.Section3.TwoChords
