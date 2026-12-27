import CoulombR3.Section3.PlainRestrict
import CoulombR3.Section3.CoarseTheorem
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

def factor (r : Coordinates.Range) (B : ExtendedBackground) (Z A : ℝ)
    (k b : ℕ) (q : Branch H) (m₀ : Mode H) :=
  TreeVolume.cap B ^ Fintype.card H.verts * Price r B Z k b *
    expense q (bridgeCost r B A n (coarse r H m₀))

theorem Admits.volume (a : Admits r B U bM ε d Z D₀ A b₀ k b i q m₀ o use u F₀ S₀ τ R ask)
    (sur : Survey r B U bM ε d Z D₀ A k b n) (root : q.order.z x₀ = x₀)
    (m : Measurable τ) (l : Measurable u) (h : MeasurableSet R)
    (pay : ∀ E, MeasurableSet E →
      Restriction r B U bM ε d Z D₀ A k b m₀ o x₀ F₀ use (anchorAt q x₀ i u F₀ S₀) E ask →
      raw39 r B U A q m₀ F₀ use E ≤ K) :
    payment B A τ o R (fun _ => 1) ≤ factor r B Z A k b q m₀ * K := by
  have p : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by have := sur.chart.large; omega)
  obtain ⟨T,E,hT,_,hE,eq,c,f⟩ := a.project x₀ p m l h
    (measurable_const (a:=(1:ℝ≥0∞)))
  have b := sur.vol m hT measurable_const (measurable_const.indicator hE) root f
  rw [integrate,lintegral_indicator hE,setLIntegral_one,← mul_assoc] at b
  exact eq.le.trans (b.trans (mul_le_mul_right (pay E hE c) _))

lemma Admits.weaken {ask' : GroupSystem n → TreeVolume.Times q → Prop}
    (a : Admits r B U bM ε d Z D₀ A b₀ k b i q m₀ o use u F₀ S₀ τ R ask)
    (c : ∀ P v, ask P v → ask' P v) :
    Admits r B U bM ε d Z D₀ A b₀ k b i q m₀ o use u F₀ S₀ τ R ask' := by
  intro y v l
  obtain ⟨P,e,t,g,h,b⟩ := a _ _ l
  exact ⟨P,e,t,g,h,c P v b⟩
end
end CoulombR3.Section3.FirstEquality
