import CoulombR3.Section3.PlainReading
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

variable {y : State n} {z : Phases (Ed q) × PhasePoint}
  (a : Realizes r B U bM ε d Z D₀ A b₀ k b i q m₀ v (u v) F₀ S₀ P)

include a
lemma at_anchor (h : history P 0 = y) (j : H.verts) (l : Fin n) :
    watch l y ((scene q i v (u v) F₀ S₀).L.anchor j) =
      history P ((scene q i v (u v) F₀ S₀).L.anchor j) l := by
  rw [watch,← h,a.runs _ (a.fits j),Layout.anchor,max_eq_left (le_max_right ..)]

lemma snap_datum (h : history P 0 = y) (o : Orientation q) (use : Set (Ed q)) (j : Ed q)
    (f : j.val ∈ q.order.forest.edgeSet) :
    snap o use u i F₀ S₀ (y,v) j = datum o use v (scene q i v (u v) F₀ S₀) P j := by
  simp only [snap,datum,f,true_and]
  split
  · rw [at_anchor a h,at_anchor a h,Layout.anchor,cast_zero _ (le_max_right ..)]
    rfl
  rw [watch,watch,← h,a.runs _ (visible_upper a j)]
  rfl

lemma snap_truth (h : history P 0 = y) (o : Orientation q) (use : Set (Ed q)) (j : Ed q)
    (f : lost q j) : snap o use u i F₀ S₀ (y,v) j = truth o v P j := by
  unfold lost at f
  simp only [snap,f,false_and,and_false,↓reduceIte]
  rw [watch,watch,← h,a.runs _ (visible_upper a j)]
  rfl

lemma identify (h : history P 0 = y) :
    code q s (pack v z) = code q s (picture o x₀ use u i F₀ S₀ (y,v)) ↔
      Related o x₀ use v (scene q i v (u v) F₀ S₀) s P z := by
  simp only [code,picture,TreeVolume.pack,Prod.mk.injEq,at_anchor a h]
  constructor
  · rintro ⟨_,e,h₁,h₂⟩
    refine ⟨e,fun j g => ?_,fun j g => ?_⟩
    · simpa only [show ¬lost q j from not_not.mpr g,↓reduceIte,snap_datum a h o use j g]
        using congrFun h₁ j
    simpa only [g,↓reduceIte,snap_truth a h o use j g] using congrFun h₂ j
  intro b
  refine ⟨rfl,b.root,?_,?_⟩
  · funext j
    split
    · rfl
    rename_i l
    have e := not_not.mp (show ¬(j.val ∉ q.order.forest.edgeSet) from l)
    exact (b.kept j e).trans (snap_datum a h o use j e).symm
  funext j
  split
  · rename_i l; rw [snap_truth a h o use _ l]; exact b.free j l
  rfl
end
end CoulombR3.Section3.FirstEquality
