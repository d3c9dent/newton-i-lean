import CoulombR3.Section3.PlainCompact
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

lemma put_meas (q : Branch H) (e : Sym2 (Fin n)) :
    Measurable (fun v => putTimes q v e) := by
  by_cases h : e ∈ Set.range (label q)
  · obtain ⟨j,rfl⟩ := h
    simp_rw [put_eq]
    exact measurable_pi_apply _
  simp_rw [put_out _ _ h]
  exact measurable_const

lemma anchors_meas (m : Measurable u) (j : H.verts) :
    Measurable (fun v => q.order.anchors (putTimes q v) (u v) j) := by
  unfold Order.anchors setRoot
  cases lock q.order.blank q.order.R q.order.moves j with
  | none => exact (measurable_pi_apply j).comp m
  | some e => exact (put_meas q _).max measurable_const

lemma time_meas (m : Measurable u) (j : H.verts) :
    Measurable (fun v => Tree.time q.order.forest q.order.z (putTimes q v)
      (q.order.anchors (putTimes q v) (u v)) j) := by
  unfold Tree.time
  split
  · exact anchors_meas m _
  exact put_meas q _

lemma anchor_meas (m : Measurable u) (j : H.verts) :
    Measurable (fun v => (scene q i v (u v) F₀ S₀).L.anchor j) := by
  change Measurable (fun v => max ((Tree.gauge q.order.forest q.order.R q.order.z
    (putTimes q v) (q.order.anchors (putTimes q v) (u v))).clock j) 0)
  refine Measurable.max ?_ measurable_const
  simp only [Tree.gauge]
  split
  · exact anchors_meas m _
  split
  · exact (time_meas m _).max measurable_const
  exact put_meas q _

lemma visible_upper (e : Realizes r B U bM ε d Z D₀ A b₀ k b i q m₀ v t₀ F₀ S₀ P)
    (j : Ed q) : v j ≤ P.t₁ := by
  have h := mem_label e.span.2.1 j
  obtain ⟨t,rfl,_,_,_,_,a⟩ := e
  exact (a.valid.time _ h).1.2
end
end CoulombR3.Section3.FirstEquality
