import CoulombR3.Section3.SeedCounts
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace CoulombR3.Section3.Specification
open Section1 Section2 SimpleGraph Section2.Sync FirstEquality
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


variable {D : Full n} {b₁ η : ℝ} {R₁ : ℕ}
variable {I₀ : Full n} {f₀ : Sym2 (Fin n) → LocalEdge P}
open Coordinates.Tree
attribute [local instance high] Replay.liveEq

structure Lengths (q : Branch H) (J : H.coe.Subgraph) : Prop where
  outer : (covered q.order.π.outside).card + 2*graphNullity J.coe ≤ 2*graphNullity H.coe
  inner : graphNullity J.coe ≤ 1 → q.order.π.core.card ≤ graphNullity J.coe
  off : ∀ e ∈ covered q.order.π.outside, e ∉ J.edgeSet
  core : ∀ e ∈ q.order.π.core, e ∈ J.edgeSet

variable (h : r.Assets B A b₀ k i H hn hc) (s₁ : r.SeedInfo B A b₀ k hn hc J cut)
include h s₁

lemma internal_count {Y : List (Sym2 J.verts)} (u : ScheduledInternal J.coe
    (inside J (r.blk H hn hc i)) (cost B A H hn hc ∘ embedEdge J)
      (r.aCut P i) (r.bCut P i) j cut Y) (v : graphNullity J.coe ≤ 1) :
    (lift Subtype.val Y).card ≤ graphNullity J.coe := by
  obtain ⟨_,d⟩ := seed_end h s₁ ⊥
  refine (List.toFinset_card_le _).trans ?_
  rw [List.length_map]
  refine inner_length d.split.connected.coe d.split.subgraph
    (fun x y z a b => Subtype.ext (h.limits.mt x.val y.val z.val a b)) u ?_ v
  intro e t
  refine ⟨(s₁.ask e t).1,fun b => (s₁.ask e t).2.not_gt (h.force _ ?_).1⟩
  induction e using Sym2.inductionOn with | _ x y => exact b

lemma external_count {X Y : List (Sym2 H.verts)} (ξ : J.verts)
    (ac : (J.spanningCoe.deleteEdges {e | e ∈ Y}).IsAcyclic)
    (log : let D := trim H.coe J.spanningCoe Y
           let R := shell J (r.blk H hn hc i) Y
           ∃ S Q, firstPrune D R ξ.val S Q ∧
             Schedule D R (some (R.connectedComponentMk ξ.val))
               (priority R (cost B A H hn hc)) (r.aCut P i) (r.bCut P i) 0 S X j) :
    X.toFinset.card + 2*graphNullity J.coe ≤ 2*graphNullity H.coe := by
  have sub : (r.blk H hn hc i).deleteEdges J.edgeSet ≤ r.blk H hn hc i := deleteEdges_le _
  obtain ⟨_,d⟩ := seed_end h s₁ ⊥
  refine (Nat.add_le_add_right (List.toFinset_card_le X) _).trans
    (outer_length h.conn.coe d.split.connected ξ (sub.trans h.limits.sub)
      (fun x y z a b => h.limits.mt x y z (sub a) (sub b)) ?_ Y ac log)
  intro x y a m
  rw [deleteEdges_adj] at a
  exact a.2 (d.split.sep _ _ a.1 m)

end
end CoulombR3.Section3.Specification
