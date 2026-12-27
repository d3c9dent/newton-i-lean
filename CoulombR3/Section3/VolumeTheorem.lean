import CoulombR3.Section3.VolumeLaws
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

def laws (w : Coordinates.Range) (B : ExtendedBackground) (U : Pins.Calibration) (A : ℝ)
    (q : Branch H) (m : Mode H) (F₀ : Set (Sym2 (Fin n))) (use : Set (Ed q)) :=
  pinLaw (tariff w B U A q m F₀ use)

theorem Survey.vol (a : Survey w B U M ε d Z D A k b n)
    (mt : Measurable τ) (mr : MeasurableSet R) (mp : Measurable f) (mg : Measurable g)
    (root : q.order.z x = x)
    (live : Admitted w B U M ε d Z D A b₀ k b i q m o x use u F₀ S₀ τ R f g) :
    payment B A τ o R f ≤ cap B ^ Fintype.card H.verts * Price w B Z k b *
      (expense q (bridgeCost w B A n (coarse w H m)) * integrate (laws w B U A q m F₀ use) g) :=
  a.chart.invest mt mr mp mg root live (tariff_meas w B U A q m F₀ use) (tariff_fin w B U A q m F₀ use)
    (fun _ _ _ r p _ rel => a.price r p rel)

/-- p:vol. The factors are explicit, with no pin-cost hypothesis. The
    Borel time law is the physical pulse weight by physical_omega. -/
theorem proposition_3_9_vol (cl : w.Clocks B U M) (cur : Curvature B) (e : w.Tiny ε)
    (slots : Pins.Slots w.g w.ν d) (small : w.γ < Restoration.top w) :
    ∀ᶠ Z : ℝ in atTop, ∀ D : ℝ, 0 < D → D ≤ 1 → ∀ k b : ℕ,
    ∀ᶠ A : ℝ in 𝓝[>] 0, ∀ᶠ n : ℕ in atTop,
    ∀ {H : Full n} {q : Branch H} {m : Mode H} {i : ℕ} {b₀ : ℝ}
      {o : Orientation q} {x : H.verts} {use : Set (Ed q)}
      {u : Times q → H.verts → ℝ} {F₀ : Set (Sym2 (Fin n))} {S₀ : Set (Sym2 H.verts)}
      {τ : State n → ℝ} {R : Set (State n × Times q)}
      {f : State n × Times q → ℝ≥0∞} {g : Config (Ed q) → ℝ≥0∞},
    Measurable τ → MeasurableSet R → Measurable f → Measurable g → q.order.z x = x →
    Admitted w B U M ε d Z D A b₀ k b i q m o x use u F₀ S₀ τ R f g →
    payment B A τ o R f ≤ cap B ^ Fintype.card H.verts * Price w B Z k b *
      (expense q (bridgeCost w B A n (coarse w H m)) * integrate (laws w B U A q m F₀ use) g) := by
  filter_upwards [surveys cl cur e slots small] with Z a
  intro D dp du k b
  filter_upwards [a D dp du k b] with A p
  filter_upwards [p] with n a H q m i b₀ o x use u F₀ S₀ τ R f g t r h j z y
  exact a.vol t r h j z y

theorem Admitted.pulse
    (live : Admitted w B U M ε d Z D A b₀ k b i q m o x use u F₀ S₀ τ R f g)
    (h : (a₀,v) ∈ R) :
    ∃ P, history P 0 = a₀ ∧ τ a₀ = P.t₁ ∧
      Realizes w B U M ε d Z D A b₀ k b i q m v (u v) F₀ S₀ P ∧
      ∀ j, omega B A τ o a₀ j =
        P.pulseWeightMeasure (o.child j) (o.father j) B.T B.Tbar A := by
  obtain ⟨P,z,r,y,_⟩ := live _ _ h
  subst a₀
  exact ⟨P,rfl,r,y,physical_omega y.physical_copy (y.ends.trans B.hT_le_one) B A r o⟩

end
end CoulombR3.Section3.TreeVolume
