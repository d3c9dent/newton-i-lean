import CoulombR3.Section3.SpeedPrice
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

variable (num : LocalNumbers r θ η) (row : Row r.p ρ h)

variable (st : Stage r B A b₀ η ρ h k hn hc I₀ (a.J.map H.hom) e Q)
    (vc : a.Compatible B U A ε D₀ Z b₀ k hn hc)
    (cut : a.cut = none)
    (lo : 1/3-ρ ≤ M)

include run num row st vc cut lo in
lemma offer_hit (ok : Scale r B A P)
    (up : SmallEdges B A M hn hc (a.J.map H.hom) ∨ 1 ≤ M)
    (peak : ∃ j ∈ (a.J.map H.hom).edgeSet, (n:ℝ)^(M-θ) ≤ Section3.total B A (labels hn hc) j) :
    ((quote a B data.field (limit r k η) M ρ h θ).test (Seat.zero a)).Captures
      B U bM d Z A k b hn hc 1 := by
  have p := run.ready.setup.prices.one
  refine Bill.capture vc run.ready _ (price num row st vc cut lo run.panel.pos peak) ?_
  intro t l z rel
  change _ ∈ region a B data.field (limit r k η) M ρ
  unfold region
  split
  · rename_i live
    have a₁ := up.resolve_right live.2.not_ge
    obtain ⟨w,m,b⟩ := st.high
    obtain ⟨y,u,v,y₁⟩ := endpoints a st.meet
    have n : u ≠ y := fun g => e.property.1.ne (v.symm.trans
      ((congrArg (code a) g.symm).trans y₁))
    obtain ⟨s,j,r₁⟩ := st.near.2
    rw [←v,←y₁] at r₁
    exact event_mem l vc rel run.panel st.grown live.1 ok
      (by linarith [row.high]) (by linarith [row.high,num.step])
      a₁ st.card n _ j r₁ (fits num row cut p lo (b.trans (a₁ w m)))
  have h₁ := root_bounded l vc rel run.panel
  change z.2 ∈ Metric.closedBall (0 : PhasePoint) (sizeR r B)
  rwa [Metric.mem_closedBall,dist_zero_right]

def plan (r : Coordinates.Range) (n : ℕ) (B : ExtendedBackground) (L : RoughSpatialField)
    (l : ℕ) (ρ h θ : ℝ) : Plan r n (countM θ) :=
  fun a i => (quote a B L l (level i) ρ h θ).test (Seat.zero a)

include run pr num row in
lemma admit (ok : Scale r B A P) (hit : alarm r B A ρ h hn hc)
    (en : Within r B A data.field (limit r k η) ρ h θ n) :
    (file (plan r n B data.field (limit r k η) ρ h θ) B U A θ).Admits
      B U bM d ε D₀ Z A b₀ η k b hn hc := by
  obtain ⟨I,D,e,Q,w⟩ := grow_pair run pr row hit
  have q := w.near.1
  rw [(physical pr.pref.first).size] at q
  have low : ∃ i ∈ D.edgeSet, (n:ℝ)^(1/3-ρ) ≤ Section3.total B A (labels hn hc) i := by
    obtain ⟨i,h,t⟩ := w.high
    exact ⟨i,h,(third run.panel.positive q).trans t⟩
  obtain ⟨i,f,u,m⟩ := grid num.pos (by linarith [run.panel.size]) low row.high row.pos.le
  refine enroll w.grown i ?_
  intro H a e₁ cut vc
  subst D
  exact ⟨quote_cost run row w cut f en,offer_hit run num row w vc cut f ok u m⟩

end
end CoulombR3.Section3.VelocityTest
