import CoulombR3.Section3.PlainAnchor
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

def watch (j : Fin n) (y : State n) (t : ℝ) := motion (y,t) j

def snap (o : Orientation q) (use : Set (Ed q)) (u : TreeVolume.Times q → H.verts → ℝ)
    (i : ℕ) (F₀ : Set (Sym2 (Fin n))) (S₀ : Set (Sym2 H.verts))
    (p : State n × TreeVolume.Times q) (j : Ed q) : PhasePoint :=
  let a := if j.val ∈ q.order.R.edgeSet ∧ j.val ∈ q.order.forest.edgeSet ∧ j ∉ use then
    (scene q i p.2 (u p.2) F₀ S₀).L.anchor (o.child j) else p.2 j
  castPin a (watch (o.child j) p.1 a - watch (o.father j) p.1 a)

def picture (o : Orientation q) (x : H.verts) (use : Set (Ed q)) (u : TreeVolume.Times q → H.verts → ℝ)
    (i : ℕ) (F₀ : Set (Sym2 (Fin n))) (S₀ : Set (Sym2 H.verts))
    (p : State n × TreeVolume.Times q) : Config (Ed q) :=
  pack p.2 (snap o use u i F₀ S₀ p,
    watch x p.1 ((scene q i p.2 (u p.2) F₀ S₀).L.anchor x))

def code (q : Branch H) (s : ℝ) (p : Config (Ed q)) :
    TreeVolume.Times q × PhasePoint × (Ed q → PhasePoint) × (Ed q → Cell) :=
  (observedTimes p.1,p.2,(fun j => if lost q j then 0 else (p.1 j).2),
    fun j => if lost q j then cell s (p.1 j).2 else 0)

lemma code_meas (q : Branch H) (s : ℝ) : Measurable (code q s) := by
  refine Measurable.prodMk ?_ (measurable_snd.prodMk (Measurable.prodMk ?_ ?_))
  · exact measurable_pi_iff.mpr fun j => ((measurable_pi_apply j).comp measurable_fst).fst
  · apply measurable_pi_iff.mpr; intro j
    by_cases h : lost q j
    · simp [h]
    simp only [h,↓reduceIte]
    exact ((measurable_pi_apply j).comp measurable_fst).snd
  · apply measurable_pi_iff.mpr; intro j
    by_cases h : lost q j
    · simp only [h,↓reduceIte]
      exact (measurable_cell _).comp ((measurable_pi_apply j).comp measurable_fst).snd
    simp [h]

lemma watch_meas {X : Type} [MeasurableSpace X] {y : X → State n} {t : X → ℝ}
    (p : 0 < (n:ℝ)) (a : Measurable y) (b : Measurable t) (j : Fin n) :
    Measurable fun i => watch j (y i) (t i) :=
  (measurable_pi_apply _).comp ((motion_meas p).comp (a.prodMk b))

lemma picture_meas (p : 0 < (n:ℝ)) (m : Measurable u) :
    Measurable (picture o x₀ use u i F₀ S₀) := by
  have a : Measurable (fun y => snap o use u i F₀ S₀ y) := by
    apply measurable_pi_iff.mpr
    intro j
    let t (y : State n × TreeVolume.Times q) :=
      if j.val ∈ q.order.R.edgeSet ∧ j.val ∈ q.order.forest.edgeSet ∧ j ∉ use then
        (scene q i y.2 (u y.2) F₀ S₀).L.anchor (o.child j) else y.2 j
    have mt : Measurable t := by
      unfold t
      split
      · exact (anchor_meas m _).comp measurable_snd
      exact (measurable_pi_apply _).comp measurable_snd
    have b := (watch_meas p measurable_fst mt (o.child j)).sub
      (watch_meas p measurable_fst mt (o.father j))
    exact (b.fst.add ((mt.min measurable_const).smul b.snd)).prodMk b.snd
  exact pack_measurable.comp (measurable_snd.prodMk
    (a.prodMk (watch_meas p measurable_fst ((anchor_meas m _).comp measurable_snd) x₀)))
end
end CoulombR3.Section3.FirstEquality
