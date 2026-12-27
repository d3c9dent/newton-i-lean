import CoulombR3.Section3.VolumeTime
import CoulombR3.Section3.VolumeBundle
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace CoulombR3.Section3.TreeVolume
open Section1 Section2 Section2.Particles Diagonal Orbit Coordinates
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {n : ℕ}


open SimpleGraph Sync PinMoment Repeat Pins.Powers
variable {P Q : GroupSystem n} {T : Twin P Q} {H : Full n} {B : ExtendedBackground}
  {U : Pins.Calibration} {A M d Z D Y C v : ℝ} {k i j b : ℕ} {t : Pins.Times n}
  {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {hc' : Q.cls = fun _ => 0}
  {w : Coordinates.Range} {ε : ℝ}
attribute [local irreducible] wide levels fine size

open Replay Reduction.Blocks Coordinates.Range Restoration
variable {q q' : Branch H} {m m' : Mode H} {b₀ η : ℝ}
    {t₀ : H.verts → ℝ} {F₀ : Set (Sym2 (Fin n))} {S₀ : Set (Sym2 H.verts)}
    {x y z : H.verts}
variable {v : Times q} {o : Orientation q} {r : Rows q x}
    {c : Scene H} {z₀ z₁ : Phases H.verts} {a₀ : State n} {s : ℝ}
    {l : Extra q x → Cell}

variable {use : Set (Ed q)} {u : Times q → H.verts → ℝ}
    {R : Set (State n × Times q)} {f : State n × Times q → ℝ≥0∞}
    {g : Config (Ed q) → ℝ≥0∞} {ρ : Ed q → RoughPin → ℝ≥0∞} {K : ℝ≥0∞}


variable {τ : State n → ℝ}

def omega (B : ExtendedBackground) (A : ℝ) (τ : State n → ℝ)
    (o : Orientation q) (y : State n) (e : Ed q) :=
  volume.withDensity (fun t => density B A τ (o.child e) (o.father e) (y,t))

def payment (B : ExtendedBackground) (A : ℝ) (τ : State n → ℝ)
    (o : Orientation q) (R : Set (State n × Times q)) (f : State n × Times q → ℝ≥0∞) :=
  ∫⁻ y, ∫⁻ t, R.indicator f (y,t) ∂Measure.pi (omega B A τ o y) ∂samples B (Fin n)

def priceAt (B : ExtendedBackground) (A : ℝ) (τ : State n → ℝ)
    (o : Orientation q) (e : Ed q) (p : State n × Times q) :=
  density B A τ (o.child e) (o.father e) (p.1,p.2 e)

def weighed (B : ExtendedBackground) (A : ℝ) (τ : State n → ℝ) (o : Orientation q)
    (f : State n × Times q → ℝ≥0∞) (p : State n × Times q) :=
  (∏ e, priceAt B A τ o e p) * f p

theorem physical_omega (h : Physical P) (u : P.t₁ ≤ 1) (B : ExtendedBackground)
    (A : ℝ) (r : τ (history P 0) = P.t₁) (o : Orientation q) (e : Ed q) :
    omega B A τ o (history P 0) e =
    P.pulseWeightMeasure (o.child e) (o.father e) B.T B.Tbar A :=
  time_measure h u B A r _ _

theorem weighed_meas (p : 0 < (n:ℝ)) (B : ExtendedBackground) (A : ℝ)
    (m : Measurable τ) (o : Orientation q) (h : Measurable f) :
    Measurable (weighed B A τ o f) :=
  (Finset.measurable_prod _ (fun e _ => (density_meas p B A m (o.child e) (o.father e)).comp
    (measurable_fst.prodMk ((measurable_pi_apply e).comp measurable_snd)))).mul h

theorem payment_eq (p : 0 < (n:ℝ)) (B : ExtendedBackground) (A : ℝ)
    (m : Measurable τ) (o : Orientation q) (mr : MeasurableSet R) (h : Measurable f) :
    payment B A τ o R f = total B R (weighed B A τ o f) := by
  apply lintegral_congr
  intro y
  let d : Ed q → ℝ → ℝ≥0∞ := fun e t => density B A τ (o.child e) (o.father e) (y,t)
  have md (e) : Measurable (d e) :=
    (density_meas p B A m _ _).comp (measurable_const.prodMk measurable_id)
  have e : Measure.pi (omega B A τ o y) =
      volume.withDensity (fun v : Times q => ∏ e, d e (v e)) :=
    density_pi (fun _ => volume) d md (fun _ _ => density_fin _ _ _ _ _ _)
  have mf : Measurable (fun t => R.indicator f (y,t)) :=
    (h.indicator mr).comp (measurable_const.prodMk measurable_id)
  rw [e,lintegral_withDensity_eq_lintegral_mul _ (measurable_tensor md) mf]
  apply lintegral_congr
  intro t
  simp only [Pi.mul_apply]
  by_cases a : (y,t) ∈ R
  · rw [indicator_of_mem a, indicator_of_mem a]; rfl
  rw [indicator_of_notMem a, indicator_of_notMem a,mul_zero]

theorem integrate_eq {d : Ed q → RoughPin → ℝ≥0∞} (m : ∀ e, Measurable (d e))
    (fin : ∀ e y, d e y ≠ ⊤) (h : Measurable g) (K : ℝ≥0∞) :
    integrate (fun _ => volume) (fun y => K * chargePins d g y) =
      K * integrate (pinLaw d) g := by
  rw [separate m fin h,←split_pins (charged m h),integrate,lintegral_const_mul _ (charged m h)]

end
end CoulombR3.Section3.TreeVolume
