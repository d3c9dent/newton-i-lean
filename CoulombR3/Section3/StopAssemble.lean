import CoulombR3.Section3.StopPast
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace CoulombR3.Section3.Stop
open Section1 Section2 SimpleGraph Section2.Sync FirstEquality
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] {G D : SimpleGraph V} {m k n : ℕ} {N M ζ x : ℝ} {w : Sym2 V → ℝ}



open Section2.Particles Orbit Diagonal
variable {P : GroupSystem n} {r : Coordinates.Range} {B : ExtendedBackground}
  {A D₀ Z : ℝ} {H : Full n} {hn : 3 ≤ n} {hc : P.cls = fun _ => 0}
  {f : Sym2 (Fin n) → LocalEdge P} {M₀ : ℕ}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine

open Repeat
variable {p : LocalTestParams} {y : State n}

open PrefixMass
variable {s t : ℝ} {e : LocalEdge P}

open TreeVolume
variable {b β γ c : ℝ}

lemma stopped (v : IsOrbit B y B.T P) (l : Track B A P)
    (u : GoodStart r B A b M₀ y) (fl : Floor r b) (k : 200 ≤ r.K)
    (pr : Pressure r D₀ Z n) (h : First (fires r B A D₀ Z l.size3 l.one) B.T s) :
    StopData r B A D₀ Z M₀ y l.size3 (l.sliced (segment v h.mem)).one := by
  let m := segment v h.mem
  have a := v.prefix_orbit l m
  have p := v.start_pos l u fl k h
  have b := l.limits m r D₀ Z (fun _ w z => h.before _ w (.inl z)) p
  have g := pr (l.sliced m) l.size3 (l.sliced m).one b
  have q := l.quiet m r (fun _ w z => h.before _ w (.inr (.inl z))) p
  have fan := u.fan a g.arms g.large
  have j := l.at_local m r p (fun _ w z => h.before _ w (.inr (.inr z)))
  have f : r.Prefixes B A (l.slice m) := by
    intro i c
    refine ⟨State n,inferInstance,trial B n,y,s,a,u.base.regular.1,u.dist,u.probe,
      g.tree,g.arms,g.pairs,j i c⟩
  exact ⟨a,p,⟨f,q,fan,b⟩,g.high,fun _ w z => h.before _ w ((l.previous m w.2.le).mp z),
    h.hit.imp_right ((l.acted m b g.high).mp)⟩

lemma observe (S : Set (State n)) (ms : MeasurableSet S) (u : ∀ y : S, GoodStart r B A b M₀ y.val)
    (ap : 0 < A) (fl : Floor r b) (k : 200 ≤ r.K) (hn : 3 ≤ n)
    (pr : Pressure r D₀ Z n) :
    ∃ w : Observation r B A D₀ Z M₀ n, w.S = S ∧
      ∀ y : w.S, StopData r B A D₀ Z M₀ y.val w.hn (w.hc y) := by
  obtain ⟨Q,v⟩ := extend_paths u hn
  let h := sample_family v hn ap
  obtain ⟨τ,m,first⟩ := h.first r D₀ Z hn
  let cut y := segment (v y) (first y).mem
  let z y := stopped (v y) (h.track y) (u y) fl k pr (first y)
  let clock := fun y : State n => if hy : y ∈ S then τ ⟨y,hy⟩ else 0
  have mc : Measurable clock := m.dite (g:=fun _ => 0) measurable_const ms
  let w : Observation r B A D₀ Z M₀ n := {
    S := S, m := ms, τ := clock, clock := mc, hn := hn
    P := fun y => (h.track y).slice (cut y)
    hc := fun y => (h.flow y).one
    start := fun y => (v y).input
    stop := fun y => by change clock y.val = τ y; simp only [clock,dite_eq_left y.property]
    good := fun y => (z y).prep }
  exact ⟨w,rfl,z⟩

end
end CoulombR3.Section3.Stop
