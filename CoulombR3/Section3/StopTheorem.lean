import CoulombR3.Section3.StopReduction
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

variable {u v : ∀ n : ℕ, State n → Prop}

theorem first_equality (ap : 0 < A) (k : 200 ≤ r.K)
    (h : High B (fun _ => probed B r.β r.γ r.c))
    (w : High B (fun _ => packed B A r.C M₀))
    (pr : ∀ᶠ n : ℕ in atTop, Pressure r D₀ Z n)
    (plain : PlainBound r B A D₀ Z M₀) :
    High B (fun _ => Witness r B A D₀ Z M₀) := by
  obtain ⟨b,bp,fl⟩ := floor_exists r k
  have u := good_start h w ap bp
  apply use_rare (no_equality plain) u.full
  filter_upwards [pr,eventually_ge_atTop 3] with n p hn
  let S := High.domain B (fun _ => GoodStart r B A b M₀) n
  obtain ⟨q,e,g⟩ := observe S High.dom_meas (fun y => High.valid y.property) ap fl k hn p
  refine ⟨q,fun y z => ?_⟩
  let x : q.S := ⟨y,by rw [e];exact z⟩
  exact ⟨x,rfl,fun d => ⟨_,_,_,g x,d⟩⟩


theorem finish (ap : 0 < A) (k : 200 ≤ r.K)
    (h : High B (fun _ => probed B r.β r.γ r.c))
    (w : High B (fun _ => packed B A r.C M₀))
    (pr : ∀ᶠ n : ℕ in atTop, Pressure r D₀ Z n)
    (plain : PlainBound r B A D₀ Z M₀)
    (rest : Rare r B A D₀ Z M₀ (fun hn hc => alert r B A hn hc)) :
    High B (fun _ => Whole r B A D₀ Z M₀) := by
  obtain ⟨b,bp,fl⟩ := floor_exists r k
  have u := good_start h w ap bp
  let S := High.domain B (fun _ => GoodStart r B A b M₀)
  have a : ∀ᶠ n : ℕ in atTop, ∃ q : Observation r B A D₀ Z M₀ n, q.S = S n ∧
      ∀ y : q.S, StopData r B A D₀ Z M₀ y.val q.hn (q.hc y) := by
    filter_upwards [pr,eventually_ge_atTop 3] with n p hn
    exact observe (S n) High.dom_meas (fun y => High.valid y.property) ap fl k hn p
  classical
  let p n (q : Observation r B A D₀ Z M₀ n) := q.S = S n ∧
    ∀ y : q.S, StopData r B A D₀ Z M₀ y.val q.hn (q.hc y)
  let L n := if v : ∃ q, p n q then v.choose.crossing else ∅
  have small := plain_decay plain L (by
    filter_upwards [a] with n v
    have r : ∃ q, p n q := v
    exact ⟨r.choose,by unfold L; rw [dite_eq_left r]⟩)
  have e : High B fun n y => y ∉ L n := by
    unfold High; simp only [not_not,ofPred_mem_eq]; exact small
  apply use_rare rest (u.full.both e)
  filter_upwards [a] with n v
  have g : ∃ q, p n q := v
  let q := g.choose
  have pq : p n q := g.choose_spec
  refine ⟨q,fun y z => ?_⟩
  let x : q.S := ⟨y,by rw [pq.1];exact z.1⟩
  have d := pq.2 x
  have ne : ¬ equal r B A D₀ Z q.hn (q.hc x) := by
    rintro ⟨i,m,t⟩
    apply z.2
    unfold L;rw [dite_eq_left g]
    exact mem_iUnion₂.mpr ⟨i,m,x,rfl,t⟩
  refine ⟨x,rfl,fun ng => ?_⟩
  have u := d.terminal.resolve_right (not_or.mpr ⟨ne,ng⟩)
  exact ⟨q.P x,q.hn,q.hc x,by rw [←u]; exact d.sys,d.prep⟩

end
end CoulombR3.Section3.Stop
