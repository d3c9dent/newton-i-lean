import CoulombR3.Section3.AnchorExchange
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


variable {u v a₀ ρ ρ₀ t₁ t₂ c₀ : ℝ} {f : R3 → R3}

variable {X Y W' : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace W']
    {ξ : I} {ν₁ : I → Measure RoughPin} {μ : Measure X} {ρ₁ : Measure Y}
    {f₁ : X → ℝ≥0∞} {K₁ K₂ : ℝ≥0∞}

abbrev PinsLeft (i : I) := Others i → RoughPin
abbrev Input (i : I) := RoughPin × Pair × PinsLeft i
structure Model (i : I) where
  test : Input i → ℝ≥0∞
  center : Input i → PhasePoint
  edge : Input i → PhasePoint
  mt : Measurable test
  mc : Measurable center
  me : Measurable edge

namespace Model
variable (g : Model ξ)

def costs (ν₁ : I → Measure RoughPin) (J : ℝ≥0∞) :=
  ∀ j x, (∫⁻ p, g.test (j,x,p) ∂rest ν₁ ξ) ≤ J

def first (h : Frame D I) (j : RoughPin) (p : PinsLeft h.slot) (x : PhasePoint) :
    Input h.slot := (j,h.fast j x,p)
def second (t : ℝ) (p : PinsLeft ξ) (x : Pair) : Input ξ := ((t,0),x,p)

def joint (R : ℝ) (z w : PhasePoint) (y : Input ξ) :=
  ballPart (g.center y) R z (ballPart (g.edge y) (2*R) w (g.test y))

lemma joint_m {z w : X → PhasePoint} {f : X → Input ξ} (mz : Measurable z)
    (mw : Measurable w) (mf : Measurable f) :
    Measurable (fun a => g.joint R (z a) (w a) (f a)) :=
  part_m (g.mc.comp mf) mz _ (part_m (g.me.comp mf) mw _ (g.mt.comp mf))

lemma joint_vol (R : ℝ) (y : Input ξ) :
    ∫⁻ w : Pair, g.joint R w.2 w.1 y ∂volume = area R * area (2*R) * g.test y := by
  have m : Measurable (fun w : Pair => g.joint R w.2 w.1 y) :=
    g.joint_m measurable_snd measurable_fst measurable_const
  rw [Measure.volume_eq_prod,lintegral_prod _ m.aemeasurable]
  simp only [joint,part_integral]
  rw [lintegral_const_mul _ (part_m measurable_const measurable_id' _ measurable_const),
    part_integral,mul_assoc]

def slowAt (W S R t : ℝ) (p : PinsLeft ξ) (w : Pair) (x : Pair) :=
  (rangeBox W S).indicator (fun x => g.joint R w.2 w.1 (second t p x)) x

lemma slowAt_m {t : X → ℝ} {p : X → PinsLeft ξ} {w x : X → Pair} (mt : Measurable t)
    (mp : Measurable p) (mw : Measurable w) (mx : Measurable x) :
    Measurable (fun a => g.slowAt W S R (t a) (p a) (w a) (x a)) := by
  simp only [slowAt,Set.indicator]
  exact Measurable.ite (mx range_m) (g.joint_m mw.snd mw.fst
    ((mt.prodMk measurable_const).prodMk (mx.prodMk mp))) measurable_const

def below (W S R T t : ℝ) (p : PinsLeft ξ) (w : Pair) :=
  (area T * area T)⁻¹ * ∫⁻ x, g.slowAt W S R t p w x ∂volume
lemma below_m {t : X → ℝ} {p : X → PinsLeft ξ} {w : X → Pair} (mt : Measurable t)
    (mp : Measurable p) (mw : Measurable w) {T : ℝ} :
    Measurable (fun a => g.below W S R T (t a) (p a) (w a)) :=
  measurable_const.mul (Measurable.lintegral_prod_right
    (g.slowAt_m (mt.comp measurable_fst) (mp.comp measurable_fst) (mw.comp measurable_fst)
      measurable_snd))
end Model

end
end CoulombR3.Section3.Anchor
