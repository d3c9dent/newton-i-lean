import NewtonI.Single.Change

open Filter Set Function MeasureTheory Metric SimpleGraph
open scoped ENNReal NNReal Interval Topology Sym2 Classical
open CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section3
namespace NewtonI.Coarse.Single
noncomputable section
set_option maxHeartbeats 370000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 420
set_option synthInstance.maxHeartbeats 95000
open TreeVolume CoulombR3.Section3.Coordinates CoulombR3.Section3.Coordinates.Range
open Reduction.Blocks Replay
attribute [local instance high] Replay.liveEq
open NewtonI.Single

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
include r₁ rel in
lemma impulses (tree : q.tree.IsTree) (away : Away o y₁)
    (h : Marks P o σ) (fit : IndexFit o v z₂ g) (y : H.verts) :
    Source P y.val ((allowance bg A.n)^4) ((pulses B tree y₁ σ g).force y) := by
  by_cases d : ∃ z, (flags σ).Adj y z
  · obtain ⟨z,f⟩ := d
    have b := flags_le σ f
    let j : Ed q := ⟨s(y,z),b⟩
    have u : j ∈ σ := by
      obtain ⟨⟨e,m,e₁⟩,_⟩ := (fromEdgeSet_adj _).mp f
      exact (Subtype.ext e₁ : e=j) ▸ m
    have pred := r₁.forecast rel.guess rel.center rel.space ((h j).mp u)
    have s := roughIncident_signs q.tree tree y₁ (flags σ) (fun _ => B.U.force)
      (a:=-B.Tbar) (b:=B.T) (fun _ p => (B.U.force_int p).integrableOn)
      (fun e f => (r₁.pattern h) e f) g (away.child tree j u)
    rw [fit] at s
    rcases Sym2.eq_iff.mp (show s(y,z) = s(o.child j,o.father j) from o.names j) with a|a
    · rw [a.1]
      unfold pulses
      rw [s.2]
      exact r₁.signaled rel ((h j).mp u) pred
    rw [a.1]
    unfold pulses
    rw [s.1,←turn_force]
    exact r₁.signaled rel ((hard_swap ..).mp ((h j).mp u)) pred.reverse
  have u : ¬ ∃ z, roughChild q.tree tree y₁ (flags σ) y z := fun ⟨z,_,_,m⟩ => d ⟨z,m⟩
  have l : ¬ ∃ z, roughChild q.tree tree y₁ (flags σ) z y := fun ⟨z,_,_,m⟩ => d ⟨z,m.symm⟩
  have cost := row_price r₁.setup.toEquipped r₁.matchA r₁.ready.choice rel.big
  simp only [pulses,roughIncident,dite_eq_right u,ite_eq_right l]
  exact zero_source r₁.ready.stop cost (by positivity)
    (fun j _ => r₁.absent h (not_exists.mp d) j)

variable (c₀ : Bounds bg h₀ C₀ A.n B D) (h : Marks P o σ) (fit : IndexFit o v z₂ g)
  (base : g y₁ = 0)
  (run₁ : Played B P x o v z₂ D F₁ Y₁ Z ((lay p l q v t₀).anchor x))
include r₁ rel c₀ h fit base in
lemma admissible_child (tree : q.tree.IsTree) (away : Away o y₁) (y : H.verts) :
    g y ∈ safe B tree y₁ σ y := by
  by_cases r : y=y₁
  · subst y
    rw [base]
    refine ⟨B.zero,?_,?_⟩
    · change ‖(0:R3)‖ ≤ _
      rw [norm_zero]
      exact B.radius.le
    rintro ⟨z,t,_⟩
    rw [dist_self] at t
    omega
  let j := incoming tree y₁ ⟨y,r⟩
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

include r₁ rel run₁ c₀ h fit in
lemma apart_child (away : Away o y₁) (tree : q.tree.IsTree) (a b : H.verts)
    (m : roughChild q.tree tree y₁ (flags σ) a b) (hs : s ∈ P.P.J) :
    B.U.speed (g b)*|s-(g b).1| ≤ B.C * ‖(Y₁ a).x s-(Y₁ b).x s‖ + B.C * brush P.N := by
  obtain ⟨k,e,t⟩ := m
  obtain ⟨j,rfl,rfl⟩ := away.link tree k e
  rw [fit]
  have z := rel.big
  have v₁ := (z.fixed (a:=4) (by norm_num) (by norm_num)).mul ((z.unit z.xp.le le_rfl).pow 2)
  have a₀ := (absorb P.one v₁ (by decide)).trans c₀.c
  have b₀ := (absorb P.one (v₁.mul (z.fixed (a:=2) (by norm_num) (by norm_num))) (by decide)).trans c₀.c
  apply (r₁.separation rel c₀ (h.heavy t.symm) hs).trans
  refine (mul_le_mul_of_nonneg_left
    (Played.radii r₁ run₁ rel _ _ hs).1 v₁.nonneg).trans ?_
  rw [mul_add,←mul_assoc _ 2]
  exact add_le_add (mul_le_mul_of_nonneg_right a₀ (norm_nonneg _))
    (mul_le_mul_of_nonneg_right b₀ (brush_pos P.one).le)

end
end NewtonI.Coarse.Single



