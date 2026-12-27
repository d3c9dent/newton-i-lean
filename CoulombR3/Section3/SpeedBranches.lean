import CoulombR3.Section3.SpeedRetry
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

def InternallyTree (a : Route r H) := ∀ {u v}, a.J.Adj u v → a.q.tree.Adj u v

lemma incoming (m : name e ∈ (a.J.map H.hom).edgeSet) (h : InternallyTree a) :
    ∃ (j : Ed a.q) (u v : a.J.verts), u.val = a.turn.child j ∧ v.val = a.turn.father j ∧
      a.J.Adj u.val v.val ∧ s(code a u,code a v) = name e := by
  change (a.J.map H.hom).Adj e.left e.right at m
  obtain ⟨x,y,b,p,q⟩ := m
  let j : Ed a.q := ⟨s(x,y),h b⟩
  rcases Sym2.eq_iff.mp (show s(x,y) = _ from a.turn.names j) with r|r
  · exact ⟨j,⟨x,a.J.edge_vert b⟩,⟨y,a.J.edge_vert b.symm⟩,r.1,r.2,b,
      Sym2.eq_iff.mpr (.inl ⟨p,q⟩)⟩
  exact ⟨j,⟨y,a.J.edge_vert b.symm⟩,⟨x,a.J.edge_vert b⟩,r.2,r.1,b.symm,
    Sym2.eq_iff.mpr (.inr ⟨q,p⟩)⟩

include st num vc in
lemma retry_seen (ap : 0 < A) : Illuminated a B A P :=
  lit_by_loss vc ap (st.bill.trans (by linarith [debt_le num.tiny,(a_small r.p).1,r.p.a_pos]))

include st in
lemma retry_free {u v : a.J.verts} (eq : s(code a u,code a v) = name e)
    (p : 1 < P.N) : ¬ hard B A P (code a u) (code a v) := by
  have q : bulkWeight P B.T A (code a u) (code a v) = Section3.weight B A e := by
    rcases Sym2.eq_iff.mp eq with h|h
    · rw [h.1,h.2]; rfl
    rw [h.1,h.2,bulkWeight_symm];rfl
  unfold hard
  rw [q]
  exact not_lt.mpr (st.small.trans (Real.rpow_le_rpow_of_exponent_le p.le (high_sigma r.p).2.le))

include vc life rel check in
lemma cyclical (panel : Panel r B U bM ε d Z D₀ A C k (b+1) n data)
    (vis : Illuminated a B A P) (h : ¬InternallyTree a) :
    focus a.J (TreeVolume.pack (project a.q t₀) z₂) ∈ (Seat.zero a).region B C data.field := by
  unfold InternallyTree at h
  push Not at h
  obtain ⟨u,v,p,q⟩ := h
  exact (Seat.zero a).test_mem panel life vc rel (u:=⟨u,a.J.edge_vert p⟩)
    (v:=⟨v,a.J.edge_vert p.symm⟩) (illuminated_test vis check p q)

end
end CoulombR3.Section3.VelocityTest
