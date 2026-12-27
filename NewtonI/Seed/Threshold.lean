import NewtonI.Seed.Route
import CoulombR3.Section3.SeedCancel

open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal Sym2
namespace NewtonI.Seed
open CoulombR3.Section1 CoulombR3.Section2 SimpleGraph CoulombR3.Section3
open NewtonI.Particles Physical Physical.Trial Timing
noncomputable section
set_option maxHeartbeats 1650000
set_option synthInstance.maxHeartbeats 110000
set_option maxRecDepth 5000
set_option synthInstance.maxSize 8192
open CoulombR3.Section3.Coordinates NewtonI.Coordinates Physical.PinLedger Physical.SyncPin
open CoulombR3.Section3.Coordinates.Range
open CoulombR3.Section2.Sync Reduction Reduction.Blocks Replay TreeVolume NewtonI.Tree FirstEquality
attribute [local instance high] Replay.liveEq
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine Sync.size
variable {A : Cover.Family} {P Q : Trial A} {bg : Physical.Background}
  {err C₀ a C D G c B : ℝ} {h₀ : 0 < err} {ch : FixedChoice bg err h₀}
  {n k Mp g : ℕ} {H : Full A.n} {p : PinLedger.Plan H} {q : Branch H}
  {l : List (Replay.Move H.verts)} {t₀ : H.verts → ℝ}
  {v : TreeVolume.Times q} {o : Orientation q} {use : Set (Ed q)}
open Pair hiding power
open Weights Passage NewtonI.Plain
open scoped NewtonI.Descent
variable {e f : Edge A.n} {z : Sym2 (Fin A.n)} {i : Ed q}
  {X : Sample A.n → Trial A} {E : Set (Sample A.n)} {δ : ℝ} {σ : Arc.Parameters}

variable {I J D₀ : Full A.n} {L : LocalTestParams} {u₀ : ℝ → Prop}
  {X₀ : Chart A} {j : ℕ} {b η δ : ℝ}
variable {r : ℕ} {M : SimpleGraph H.verts} {L₀ : List (Sym2 H.verts)}
    {V : H.coe.Subgraph} {x : V.verts} {cut : Option (Sym2 V.verts)}
    {ρ : H.verts → H.verts}
open NewtonI.Forest

variable {X₁ K : List (Sym2 H.verts)} {Y : List (Sym2 V.verts)}
    {zi : V.verts → V.verts} {T : Finset (Sym2 H.verts)}
    {π : CoulombR3.Section3.Coordinates.Plan H.verts}
open CoulombR3.Section3.Coordinates.Tree

variable {t : Pass bg h₀ H} {D₁ : ℝ} {y : J.verts}
open Specification (Route delta extra inverseTree inflate)

def rate (bg : Background) {V : Type} (m : Option V) : ℝ :=
  if m.isSome then 2 * lam bg else Restore.bPlus bg

lemma rate_band (bg : Background) {V : Type} (m : Option V) : Restore.Band bg (rate bg m) := by
  unfold rate
  split
  · exact Restore.prescribed bg
  exact Restore.usual bg

lemma Agrees.light (u : Agrees P t) (b : PrefixOK P ch C₀)
    {e : Sym2 H.verts} (m : t.q.order.π.middle = some e) :
    SyncPin.W P H e ≤ P.N^rate bg t.cut := by
  rw [u.1.mid] at m
  obtain ⟨d,sd,rfl⟩ := Option.map_eq_some_iff.mp m
  have k := (u.2.1 d sd).2
  have v : P.L.lam = lam bg := by rw [Trial.L,b.choice];rfl
  rw [v] at k
  simpa only [rate,sd,Option.isSome_some,ite_true] using k

lemma Agrees.high (u : Agrees P t) (b : PrefixOK P ch C₀)
    (h : rate bg t.cut ≤ D₁) :
    FirstEquality.High H.coe t.q.tree (P.eventW ∘ embedEdge H) (P.N^D₁) := by
  have g := u.1.written.full.book rfl t.sound.blank.rooted
  have bd := (rate_band bg t.cut).1.trans h
  intro level d i j edge big no
  have out : s(i,j) ∈ covered t.q.order.moves := by
    have v : s(i,j) ∈ t.q.order.π.omitted := by
      by_contra z
      exact no (t.sub (deleteEdges_adj.mpr ⟨edge,z⟩))
    rw [Order.moves,covered_append]
    rcases Finset.mem_union.mp v with he|he
    · exact Finset.mem_union_left _ he
    rcases Finset.mem_union.mp he with he|he
    · exact False.elim ((d.trans big).not_ge ((u.light b (Option.mem_toFinset.mp he)).trans
        (Real.rpow_le_rpow_of_exponent_le P.one h)))
    exact Finset.mem_union_right _ he
  have small (j : ℕ) (hj : j < t.q.order.π.count) :
      (pinRates P bg (decode t)).lo j ≤ P.N^D₁ ∧ (pinRates P bg (decode t)).hi j ≤ P.N^D₁ := by
    have k := PinLedger.slot_count ((hj.trans_le u.1.short).trans u.1.valid.2.2.2.2.2.1)
    have lo := ((pinLimits bg).tests t.i u.1.valid.1 j k).1
    exact ⟨Real.rpow_le_rpow_of_exponent_le P.one
      (show -pinA bg t.i j ≤ D₁ by linarith only [lo,Restore.bPlus_pos bg,bd]),
      Real.rpow_le_rpow_of_exponent_le P.one ((Restore.pinB_le bg t.i j).trans bd)⟩
  obtain ⟨_,_,v,_,k⟩ := group_of_high g out (d.trans big) small
  apply CoulombR3.Section3.Coordinates.around v.loop v.mem
  intro a c m ne
  have w : (decode t).U ≤ t.q.tree := by rw [← (frame t).forest]; exact t.sub
  have p₀ := u.1.valid.2.2.2.2.2.2.2.2.2.2.2.1
  have e : t.q.tree.Adj a c := edgeSet_mono w (p₀ (k (Finset.mem_erase.mpr ⟨ne,m⟩)))
  exact (show (above t.q.tree (P.eventW ∘ embedEdge H) level).Adj a c from
    ⟨e,big.trans_le (v.least _ m)⟩).reachable

abbrev subgraph (t : Pass bg h₀ H) := t.J.map H.hom
abbrev level (t : Pass bg h₀ H) := delta t.q t.J t.F

theorem Agrees.cancelA (u : Agrees P t) (b : PrefixOK P ch C₀) :
    capFactor (P.N^zeta bg) P.eventW H * (∏ e ∈ omitted t.q, P.eventW e) /
        base P bg (subgraph t) =
      (∏ e ∈ extra t.q t.J, min (P.eventW e) (P.N^zeta bg)) * inverseTree t.q t.J P.eventW := by
  have bd : rate bg t.cut ≤ zeta bg := (rate_band bg t.cut).2.trans
    (by unfold zeta;linarith only [lam_pos bg])
  have r := (u.high b bd).quotient t.span t.tree P.nn (fun e _ => (P.event_pos e).le)
    t.held.connect (fun e _ => P.event_pos e)
  have eq : Reduction.edges H \ (FirstEquality.retained H t.q.tree ∪
      Reduction.edges (t.J.map H.hom)) = extra t.q t.J := by
    ext; simp [Specification.extra,FirstEquality.omitted];tauto
  dsimp only at r
  rw [eq] at r
  exact r

end
end NewtonI.Seed

