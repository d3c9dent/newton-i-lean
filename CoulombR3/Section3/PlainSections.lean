import CoulombR3.Section3.PlainReference
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace CoulombR3.Section3.FirstEquality
open Section1 Section2 SimpleGraph Section2.Sync
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] {G D : SimpleGraph V} {m k n : ℕ} {N M ζ x : ℝ} {w : Sym2 V → ℝ}



open Section2.Particles Diagonal Orbit Coordinates PinMoment Coordinates.Range Reduction.Blocks
open Coordinates.Replay
variable {P : GroupSystem n} {H : Full n} {B : ExtendedBackground} {A b₀ : ℝ}
  {i j : ℕ} {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {r : Coordinates.Range}
  {q : Branch H} {m₀ : Mode H} {J : H.coe.Subgraph}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine

open Repeat Reduction
variable {ε D₀ Z : ℝ} {ξ : J.verts} {cut : Option (Sym2 J.verts)}

open TreeVolume
variable {U : Pins.Calibration} {d bM : ℝ} {b : ℕ} {x₀ : H.verts}
  {o : Orientation q} {v : TreeVolume.Times q} {τ : State n → ℝ}
  {μ : Sym2 (Fin n) → Measure ℝ} [∀ e, IsFiniteMeasure (μ e)]

open Restoration
variable {F₀ : Set (Sym2 (Fin n))} {S₀ : Set (Sym2 H.verts)}
  {use : Set (Ed q)} {u : TreeVolume.Times q → H.verts → ℝ}
  {R : Set (State n × TreeVolume.Times q)} {f : State n × TreeVolume.Times q → ℝ≥0∞}
  {t₀ : H.verts → ℝ} {s : ℝ}

variable {ask : GroupSystem n → TreeVolume.Times q → Prop} {K : ℝ≥0∞}
    {E₀ : Set (Config (Ed q))} {M₀ r₀ : ℕ}

variable {anchor : (Ed q → RoughPin) → ℝ} {j₀ : ℕ}

variable {E : Set (State n × Pins.Times n)} {y : State n} {p : 3 ≤ (n:ℝ)}
    {L : ℝ} {g : ℕ} {t : Pins.Times n}

def forget (q : Branch H) (a : State n × Pins.Times n) := (a.1,project q a.2)
lemma project_meas (q : Branch H) : Measurable (project q) :=
  Measurable.of_eval fun j => measurable_pi_apply (label q j)

def covering (q : Branch H) (E : Set (State n × Pins.Times n))
    (R : Set (State n × TreeVolume.Times q)) (y : State n) :=
  ∀ᵐ t ∂reference H, (y,t) ∈ E → (y,project q t) ∈ R

lemma select_core (B : ExtendedBackground) (q : Branch H) (m : MeasurableSet E) :
    ∃ R, MeasurableSet R ∧ R ⊆ forget q '' E ∧
      ∀ᵐ y ∂samples B (Fin n), covering q E R y := by
  have : BorelSpace (State n × Pins.Times n) := Prod.borelSpace
  have : BorelSpace (State n × TreeVolume.Times q) := Prod.borelSpace
  have h : Measurable (forget q) := measurable_fst.prodMk ((project_meas q).comp measurable_snd)
  obtain ⟨R,t,l,a⟩ := project_core ((samples B (Fin n)).prod (reference H)) m h
  exact ⟨R,t,l,Measure.ae_ae_of_ae_prod a⟩

def sectionMass (B : ExtendedBackground) (A : ℝ) (τ : State n → ℝ) (o : Orientation q)
    (R : Set (State n × TreeVolume.Times q)) (y : State n) :=
  Measure.pi (omega B A τ o y) (Prod.mk y ⁻¹' R)

lemma section_eq (B : ExtendedBackground) (A : ℝ) (τ : State n → ℝ) (o : Orientation q)
    (m : MeasurableSet R) (y : State n) :
    sectionMass B A τ o R y =
      ∫⁻ v, R.indicator (fun _ => (1:ℝ≥0∞)) (y,v) ∂Measure.pi (omega B A τ o y) := by
  have e : MeasurableSet (Prod.mk y ⁻¹' R) :=
    m.preimage (measurable_const.prodMk measurable_id)
  rw [sectionMass,← lintegral_indicator_one e]
  rfl

theorem section_meas (p : 0 < (n:ℝ)) (B : ExtendedBackground) (A : ℝ)
    (m : Measurable τ) (o : Orientation q) (mr : MeasurableSet R) :
    Measurable (sectionMass B A τ o R) := by
  have eq : sectionMass B A τ o R =
      fun y => ∫⁻ t, R.indicator (weighed B A τ o (fun _ => 1)) (y,t) ∂volume := by
    funext y
    let d₁ : Ed q → ℝ → ℝ≥0∞ := fun e t => density B A τ (o.child e) (o.father e) (y,t)
    have md (e) : Measurable (d₁ e) :=
      (density_meas p B A m _ _).comp (measurable_const.prodMk measurable_id)
    have e : Measure.pi (omega B A τ o y) =
        volume.withDensity (fun v : TreeVolume.Times q => ∏ e, d₁ e (v e)) :=
      density_pi (fun _ => volume) d₁ md (fun _ _ => density_fin _ _ _ _ _ _)
    have a : MeasurableSet (Prod.mk y ⁻¹' R) :=
      mr.preimage (measurable_const.prodMk measurable_id)
    rw [sectionMass,e,withDensity_apply _ a,← lintegral_indicator a]
    apply lintegral_congr
    intro v
    simp only [Set.indicator,mem_preimage,weighed,mul_one]
    rfl
  rw [eq]
  apply Measurable.lintegral_prod_right
  exact (weighed_meas p B A m o (f:=fun _ => 1) measurable_const).indicator mr

lemma section_total (B : ExtendedBackground) (A : ℝ) (τ : State n → ℝ) (o : Orientation q)
    (m : MeasurableSet R) :
    (∫⁻ y, sectionMass B A τ o R y ∂samples B (Fin n)) = payment B A τ o R (fun _ => 1) :=
  lintegral_congr (section_eq B A τ o m)

end
end CoulombR3.Section3.FirstEquality
