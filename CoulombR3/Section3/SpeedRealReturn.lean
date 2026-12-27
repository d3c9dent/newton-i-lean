import CoulombR3.Section3.SpeedBranches
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace CoulombR3.Section3.VelocityTest
open Section1 Section2 SimpleGraph Section2.Sync FirstEquality Specification
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] {G D : SimpleGraph V} {m k n : ℕ} {N M ζ x : ℝ} {w : Sym2 V → ℝ}

open Section2.Particles Diagonal Orbit Coordinates PinMoment Coordinates.Range Reduction.Blocks
open Coordinates.Replay Repeat Reduction TreeVolume Restoration TreeVolume.Kick
variable {P : GroupSystem n} {H : Full n} {B : ExtendedBackground}
  {A b₀ bM d Z D₀ ε η θ C : ℝ} {r : Coordinates.Range} {U : Pins.Calibration}
  {i j b l M₀ : ℕ} {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {K : ℝ≥0∞}
  {q : Branch H} {J : H.coe.Subgraph} {a : Route r H} {p₁ : Seat a}
  {tree : G.IsTree} {o u v y : V} {ν : V → Measure RoughPin}
  {L : RoughSpatialField} {data : RoughFieldData B.Tbar B.T}
  {R M' W s t S : ℝ}  {z z' : PhasePoint}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine Coordinates.Range.g

open PrefixMass
variable {e f : LocalEdge P} {p : LocalTestParams} {Q h ρ : ℝ}
    (tr : Stop.Track B A P)

variable {D I₀ : Full n}
    (run : Equipped r B U bM ε d Z D₀ A b₀ η θ C k b n K data)
    (pr : Prepared r B A D₀ Z M₀ hn hc)

variable (num : LocalNumbers r θ η)
    (st : Retry r B A b₀ η k hn hc I₀ (a.J.map H.hom) e f)
    (vc : a.Compatible B U A ε D₀ Z b₀ k hn hc)
    (cut : a.cut = none) {t₀ : Pins.Times n} {z₂ : Phases (Ed a.q) × PhasePoint}
    (life : (Seat.zero a).Lives B U bM d Z A k (b+1) hn hc t₀)
    (rel : (Seat.zero a).RelationAt P (project a.q t₀) z₂)
    (check : Checked B A d P a.q (project a.q t₀))

include run st vc life rel check pr
theorem in_tree (vis : Illuminated a B A P) (tree₁ : InternallyTree a)
    (paid : (1+sizeR r B) * here n ≤ TreeVolume.allowance n)
    (out₁ : Outbound B A P) :
    ∃ j : Ed a.q,
      P.r (a.turn.child j) (a.turn.father j) (pin (project a.q t₀ j)) ≤ here n ∧
      focus a.J (TreeVolume.pack (project a.q t₀) z₂) ∈ againSet (Seat.zero a) B C data.field := by
  obtain ⟨j,u,v,ci,fi,edge,eq⟩ := incoming st.meet tree₁
  have p := track run.panel.pos pr
  have rr := life.realizes vc
  have m := rr.clock j
  have sj : Seen B A P (a.turn.child j) (a.turn.father j) := by rw [←ci,←fi];exact vis edge
  refine ⟨j,(rr.near_pin run.panel.lit a.turn j run.panel.small sj (check j)).1,?_⟩
  obtain ⟨t,ht,far,cl⟩ := second_near p run.panel.lit.view.bound pr.pref paid out₁
    ⟨m.1,m.2.trans p.time⟩ st.out
  have z : ¬ hard B A P (a.turn.child j) (a.turn.father j) := by
    rw [←ci,←fi]
    exact retry_free st eq (by linarith [p.three])
  have h : ‖(actual P u.val t).1 - (actual P v.val t).1‖ ≤ 2*TreeVolume.allowance n := by
    change ‖(actual P (code a u) t).1 - (actual P (code a v) t).1‖ ≤ _
    rcases Sym2.eq_iff.mp eq with d|d
    · rw [d.1,d.2];exact cl
    rw [d.1,d.2,norm_sub_rev];exact cl
  let p₁ := Seat.zero a
  let e₀ := (TreeVolume.pack (project a.q t₀) z₂).1
  let ev : Evidence r B U bM ε d Z D₀ A k (b+1) a.mode a.turn a.origin a.F p₁.use e₀ z₂.2
      (anchorAt a.q a.origin a.i p₁.u a.F a.S e₀) :=
    ⟨P,a.i,b₀,p₁.u (project a.q t₀),a.S,rr,rel,rfl⟩
  exact returns_capture (root:=a.entry) (ξ:=a.ξ) (cut:=a.cut) (sub:=a.twigs) (i₀:=u) (i₁:=v)
    run.panel a.held a.away ev (p₁.clock_eq _) ci fi z ht far h

end
end CoulombR3.Section3.VelocityTest
