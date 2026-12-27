import CoulombR3.Section3.VolumeUniform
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

variable {I : Type} [Fintype I]

lemma net_fin (law : UniformFees w B U A n)
    (q : Branch H) (m : Mode H) (F₀ : Set (Sym2 (Fin n))) (use : Set (Ed q)) (e : Ed q) :
    IsFiniteMeasure (net w B U A q m F₀ use e) := (law q m F₀ use e).fin

lemma laws_fin (law : UniformFees w B U A n) (p : 0 < (n:ℝ))
    (q : Branch H) (m : Mode H) (F₀ : Set (Sym2 (Fin n))) (use : Set (Ed q)) (e : Ed q) :
    IsFiniteMeasure (laws w B U A q m F₀ use e) := by
  let := net_fin law q m F₀ use e
  rw [refund p]
  apply Measure.smul_finite
  unfold rebate slowTax; split <;> simp

def taxCount (F₀ : Set (Sym2 (Fin n))) (q : Branch H)
    (use : Set (Ed q)) (e : I → Ed q) :=
  (Finset.univ.filter fun i => discounted F₀ q use (e i)).card

theorem pay_subset (p : 0 < (n:ℝ)) (w : Coordinates.Range) (B : ExtendedBackground)
    (U : Pins.Calibration) (A : ℝ) (law : UniformFees w B U A n) (q : Branch H) (m : Mode H) (F₀ : Set (Sym2 (Fin n)))
    (use : Set (Ed q)) (e : I → Ed q) :
    Measure.pi (fun i => laws w B U A q m F₀ use (e i)) =
    ENNReal.ofReal ((n:ℝ)^(13*w.p.nu*taxCount F₀ q use e)) •
      Measure.pi (fun i => net w B U A q m F₀ use (e i)) := by
  let := fun i => (show SigmaFinite (laws w B U A q m F₀ use (e i)) from
    SigmaFinite.withDensity_of_ne_top' (tariff_fin w B U A q m F₀ use (e i)))
  let := fun i => net_fin law q m F₀ use (e i)
  have pay : (∏ i, rebate w F₀ q use (e i)) =
      ENNReal.ofReal ((n:ℝ)^(13*w.p.nu*taxCount F₀ q use e)) := by
    simp only [rebate,← Finset.prod_filter,Finset.prod_const,slowTax,taxCount,
      Real.rpow_mul_natCast p.le,ENNReal.ofReal_pow (by positivity : 0 ≤ (n:ℝ)^(13*w.p.nu))]
  refine Measure.pi_eq fun s _ => ?_
  rw [smul_apply,smul_eq_mul,Measure.pi_pi,←pay,←Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => by rw [refund p,smul_apply,smul_eq_mul]

theorem pay_all (p : 0 < (n:ℝ)) (w : Coordinates.Range) (B : ExtendedBackground)
    (U : Pins.Calibration) (A : ℝ) (law : UniformFees w B U A n) (q : Branch H) (m : Mode H) (F₀ : Set (Sym2 (Fin n)))
    (use : Set (Ed q)) (g : Config (Ed q) → ℝ≥0∞) :
    integrate (laws w B U A q m F₀ use) g =
      ENNReal.ofReal ((n:ℝ)^(13*w.p.nu*taxCount F₀ q use id)) *
        integrate (net w B U A q m F₀ use) g := by
  have h : Measure.pi (laws w B U A q m F₀ use) =
      ENNReal.ofReal ((n:ℝ)^(13*w.p.nu*taxCount F₀ q use id)) •
      Measure.pi (net w B U A q m F₀ use) := pay_subset p w B U A law q m F₀ use id
  rw [integrate,h,Measure.prod_smul_left,lintegral_smul_measure,integrate,smul_eq_mul]

end
end CoulombR3.Section3.TreeVolume
