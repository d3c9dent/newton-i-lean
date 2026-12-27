import CoulombR3.Section3.VolumeTheorem
import CoulombR3.Section3.VolumeReplace
import CoulombR3.Section3.VolumeExtraTime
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

def priceD (B : ExtendedBackground) (τ : State n → ℝ) (o : Orientation q)
    (e : Ed q) (y : State n) :=
  dTime B.Tbar τ (o.child e) (o.father e) y

def paymentD (B : ExtendedBackground) (A : ℝ) (τ : State n → ℝ)
    (o : Orientation q) (e : Ed q) (R : Set (State n × Times q))
    (f : State n × Times q → ℝ≥0∞) :=
  ∫⁻ y, ∫⁻ t, R.indicator f (y,t) ∂Measure.pi
    (update (omega B A τ o y) e (priceD B τ o e y)) ∂samples B (Fin n)

lemma priceD_eq (p : Physical P) (u : P.t₁ ≤ B.T)
    (a : τ (history P 0) = P.t₁) (o : Orientation q) (e : Ed q) :
    priceD B τ o e (history P 0) = P.pulseDStarMeasure (o.child e) (o.father e) B.Tbar :=
  dTime_eq p (u.trans B.hT_le_one) B.Tbar a _ _

theorem weighted_replace {I X : Type} [Fintype I] [DecidableEq I] [MeasurableSpace X]
    (μ : I → Measure X) [∀ i, IsFiniteMeasure (μ i)]
    (j : I) (h : K ≠ ⊤) (ν : Measure X) [IsFiniteMeasure ν] (d : ν ≤ K • μ j)
    (g : (I → X) → ℝ≥0∞) :
    (∫⁻ v, g v ∂Measure.pi (update μ j ν)) ≤ K * ∫⁻ v, g v ∂Measure.pi μ := by
  rw [←smul_eq_mul,←lintegral_smul_measure]
  exact lintegral_mono' (replace_bound μ j h ν d) (le_refl g)

theorem paymentD_le (ap : 0 < A) (j : Ed q)
    (live : Admitted w B U M ε d Z D A b₀ k b i q m o x use u F₀ S₀ τ R f g) :
    paymentD B A τ o j R f ≤ ENNReal.ofReal (A*Real.log n) * payment B A τ o R f := by
  unfold paymentD payment
  rw [←lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono
  intro y
  by_cases h : ∃ v, (y,v) ∈ R
  · obtain ⟨v,b₁⟩ := h
    obtain ⟨P,z,r,t,h⟩ := live.pulse b₁
    subst y
    have a := t.physical_copy
    have pn : 3 ≤ P.N := by rw [a.size]; exact t.size
    have f₁ (e : Ed q) : IsFiniteMeasure (omega B A τ o (history P 0) e) :=
      ⟨lt_top_iff_ne_top.mpr (by rw [h]; exact (star_pair a B ap pn (o.ne e)).2.2)⟩
    have f₂ : IsFiniteMeasure (priceD B τ o j (history P 0)) :=
      ⟨lt_top_iff_ne_top.mpr (by rw [priceD_eq a t.ends r]; exact (star_pair a B ap pn (o.ne j)).2.1)⟩
    have d : priceD B τ o j (history P 0) ≤ ENNReal.ofReal (A*Real.log n) •
        omega B A τ o (history P 0) j := by
      rw [priceD_eq a t.ends r,h,←a.size]
      exact (star_pair a B ap pn (o.ne j)).1
    have hpay := @weighted_replace (ENNReal.ofReal (A*Real.log n)) (Ed q) ℝ _ _ _
      (omega B A τ o (history P 0)) f₁ j ENNReal.ofReal_ne_top
      (priceD B τ o j (history P 0)) f₂ d (fun v => R.indicator f (history P 0,v))
    exact hpay
  have r : ∀ v, (y,v) ∉ R := not_exists.mp h
  simp [r]

end
end CoulombR3.Section3.TreeVolume
