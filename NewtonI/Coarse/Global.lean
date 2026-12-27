import NewtonI.Coarse.Envelope

open Filter Set Function MeasureTheory Metric SimpleGraph
open scoped ENNReal NNReal Interval Topology Sym2 Classical
open CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section3
namespace NewtonI.Coarse
noncomputable section
set_option maxHeartbeats 2100000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 6600
set_option synthInstance.maxHeartbeats 95000
open TreeVolume CoulombR3.Section3.Coordinates CoulombR3.Section3.Coordinates.Range
open Reduction.Blocks Replay
attribute [local instance high] Replay.liveEq

open NewtonI.Particles Physical Physical.Trial
open NewtonI.Coordinates NewtonI.Tree Physical.PinLedger Physical.SyncPin Timing
open NewtonI.Tree.PriceData
variable {A : Cover.Family} {P Q : Trial A}
  {bg : Physical.Background} {err C₀ : ℝ} {h₀ : 0 < err} {ch : FixedChoice bg err h₀}
  {Mp : ℕ} {H : Full A.n} {p : PinLedger.Plan H} {q : Branch H}
  {l : List (Replay.Move H.verts)} {u : PairId A.n → ℝ} {t₀ : H.verts → ℝ}
  {x y z : H.verts} {d a s C G K : ℝ} {L : Layout H.verts}
  {v : Times q} {o : Orientation q} {use : Set (Ed q)}
  {w : FixedLabels p} {tag : Set (Ed q)} {B : Kit}
  {j : Ed q} {e : Edge A.n} {i i₀ i₁ : Fin A.n} {t : ℝ}
  {σ : Finset (Ed q)} {tree : q.tree.IsTree} {away : Away o x}
  {g : H.verts → RoughPin} {D : RoughSpatialField} {z₃ : PhasePoint}
  {a₁ b₁ y₁ y₂ : H.verts}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.fine Pins.Powers.levels Sync.size

variable {z₂ : Phases (Ed q) × PhasePoint}
  {F₁ : H.verts → ℝ → R3}
  {Y₁ : ∀ y, RoughLeg B.interval D.value (F₁ y)}
  {data : RoughFieldData B.Tbar B.T}
  {W Z : ℝ}
variable (r₁ : View P ch Mp C₀ B p l q x d o v t₀ use z₂)
variable (rel : Relates P B bg v)
variable (c₀ : Bounds bg h₀ C₀ A.n B D)
  (h : Marks P o σ) (fit : IndexFit o v z₂ g) (base : g x = 0)
  (fld : Field A B D) (hr : (lay p l q v t₀).anchor x ∈ B.interval)

include r₁ in
lemma View.in_span (y : H.verts) : (lay p l q v t₀).anchor y ∈ B.interval :=
  ⟨B.zero.1.trans (r₁.anchor y).1,
    (P.P.full (r₁.anchor y)).2.trans_eq r₁.time.symm⟩

include r₁ rel c₀ h fit base in
lemma View.guarded (tree : q.tree.IsTree) (away : Away o x) (y : H.verts) :
    g y ∈ safe B tree x σ y := by
  by_cases r : y=x
  · subst y
    rw [base]
    refine ⟨B.zero,?_,?_⟩
    · change ‖(0:R3)‖ ≤ _
      rw [norm_zero]
      exact B.radius.le
    rintro ⟨z,t,_⟩
    rw [dist_self] at t
    omega
  let j := incoming tree x ⟨y,r⟩
  have e := away.endpoints tree ⟨y,r⟩
  have yj : o.child j = y := e.1
  rw [show g y = _ from (congrArg g yj.symm).trans (fit j)]
  refine ⟨(r₁.timing j).1,r₁.pin_vel rel c₀ j,?_⟩
  rintro ⟨z,t,rfl,f⟩
  have m : j ∈ σ := by
    apply (flag_at o j).mp
    rw [yj,show o.father j = _ from e.2]
    exact f.symm
  exact (r₁.forecast rel.guess rel.center rel.space ((h j).mp m)).active

include r₁ rel c₀ h fit base fld hr in
theorem View.global_test (tree : q.tree.IsTree) (away : Away o x) :
    roughGlobal q.tree tree x D (pulses B tree x σ) B.zero
      (fun _ => reset B tree x σ D g hr z₂.2) (safe B tree x σ) B.C g := by
  let z₄ := reset B tree x σ D g hr z₂.2
  let Y₁ := legs B tree x σ D z₄ g
  have w := r₁.playing rel fld tree away h fit hr
  have a := rel.big
  have m := a.unit a.xp.le le_rfl
  have nn := (m.pow 2).add (a.fixed zero_le_one (by norm_num))
  intro y
  have init : ‖vector (Y₁ y) 0‖ ≤ allowance bg A.n^2+1 := by
    have diff := (Played.close r₁ w a y P.P.zero).trans (allowance_one P.one)
    rw [norm_sub_rev] at diff
    exact (norm_le_norm_sub_add _ (P.P.z 0 y)).trans
      (by rw [add_comm];exact add_le_add (r₁.bounded rel c₀ y P.P.zero) diff)
  refine ⟨r₁.guarded rel c₀ h fit base tree away y,?_,?_⟩
  · rw [Metric.mem_closedBall,dist_zero_right,←legs_zero]
    exact init.trans ((absorb P.one nn (by decide)).trans c₀.c)
  intro s hs
  have dc := (nn.add (a.unit D.bound_nonneg c₀.field)).add (m.pow 4)
  exact (source_speed (Y₁ y) (w.signal y) r₁.ht hs).trans
    ((add_le_add (add_le_add ((norm_snd_le _).trans init) le_rfl) le_rfl).trans
      ((absorb P.one dc (by decide)).trans c₀.c))

end
end NewtonI.Coarse
