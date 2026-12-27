import CoulombR3.Section3.PlainCharge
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

theorem at_size (sur : Survey r B U bM ε d Z D₀ A k b n)
    (h : Stable r B U A n) (co : Charges r B U bM ε d Z D₀ A k b n K)
    (nr : 0 < r₀) (rp : 40 ≤ roughD0*r₀)
    (away : Away o x₀) (root : q.order.z x₀ = x₀)
    (m : Measurable τ) (l : Measurable u) (a : MeasurableSet R)
    (c : Admits r B U bM ε d Z D₀ A b₀ k b i q .plain o ∅ u F₀ S₀ τ R
      (sufficient B A d M₀ q)) :
    payment B A τ o R (fun _ => 1) ≤
      factor r B Z A k b q .plain * rateBill r B A K r₀ M₀ (rank q F₀) H := by
  apply c.volume sur root m l a
  intro E hE g
  rcases E.eq_empty_or_nonempty with e|⟨⟨y,z⟩,t⟩
  · simp [raw39,e]
  obtain ⟨p,_⟩ := g y z t
  exact pins_estimate sur h co nr rp p.earlier.span.2.1 p.earlier.span.2.2 away hE g

lemma zero_rank (s : Result r B A k i hn hc .plain q)
    (clean : H.coe.IsTree → bridges q = 0) (a : rank q F₀ = 0) :
    bridges q = 0 ∧ taxCount F₀ q ∅ id = 0 := by
  obtain ⟨l,u⟩ := Nat.add_eq_zero_iff.mp a
  exact ⟨clean (no_chord s.tree s.sub.2 l),u⟩
end
end CoulombR3.Section3.FirstEquality
