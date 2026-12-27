import NewtonI.Coarse.History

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
def Marks (P : Trial A) (o : Orientation q) (σ : Finset (Ed q)) : Prop :=
  ∀ j, j ∈ σ ↔ Hard P (o.child j) (o.father j)

lemma getMarks (P : Trial A) (o : Orientation q) : ∃ σ, Marks P o σ :=
  ⟨Finset.univ.filter (fun j => Hard P (o.child j) (o.father j)),fun _ => by simp⟩

lemma Marks.test (m : Marks P o σ) (adj : q.tree.Adj y z) :
    (flags σ).Adj y z ↔ Hard P y z := by
  let j : Ed q := ⟨s(y,z),adj⟩
  rcases Sym2.eq_iff.mp (show s(y,z) = s(o.child j,o.father j) from o.names j) with h|h
  · rw [h.1,h.2,flag_at,m]
  rw [h.1,h.2,adj_comm,flag_at,m,hard_swap]

lemma Marks.heavy (m : Marks P o σ) (a : (flags σ).Adj y z) :
    Hard P y z := (m.test (flags_le σ a)).mp a

namespace View
variable (r₁ : View P ch Mp C₀ B p l q x d o v t₀ use z₂)
include r₁

lemma pattern (h : Marks P o σ) : TreeVolume.Matches (flags σ) := by
  intro v x y a b
  exact Subtype.ext (r₁.partner (h.heavy a) (h.heavy b))

lemma retained (h : Hard P y z) : p.U.Adj y z := by
  have g := r₁.enclosed h
  refine deleteEdges_adj.mpr ⟨g,?_⟩
  intro b
  have a := r₁.ready.script
  have c := r₁.scheme
  have r := (a.ledger (u:=fun _ => 0) (t₀:=fun _ => 0)).1
  have n : s(y,z) ∈ covered l := by
    by_contra n
    exact (hard_event h).not_ge ((a.missing _ b n).2.2.1.trans
      (Real.rpow_le_rpow_of_exponent_le P.one
        (show 2*lam bg ≤ 7/10 by linarith only [(span_small (Restore.prescribed bg)).2])))
  have w := hard_event h
  have lt : P.N^d ≤ threshold P.N := Real.rpow_le_rpow_of_exponent_le P.one
    (by linarith only [(span_small c.band).2])
  obtain ⟨j,hj,k,_,gm,B,i,_⟩ := Restoration.read_book r r n
  have jt : j < Pins.Powers.count (Gcut bg) := hj.trans_le
    (a.short.trans (step_budget a.valid))
  have g₀ := (Restore.pinB_le bg p.i j).trans c.band.1
  cases k with
  | weak e₀ =>
    have eq : s(y,z) = e₀ := Finset.mem_singleton.mp gm
    subst e₀
    obtain ⟨h₁,h₂,_⟩ := pin_stage bg a.valid.1 jt
    have v₀ : -pinA bg p.i j ≤ d := by linarith only [h₁,h₂,g₀,pinLevels_pos bg (p.i+1)]
    apply w.not_ge
    apply le_trans _ lt
    exact le_trans i (Real.rpow_le_rpow_of_exponent_le P.one v₀)
  | ordinary e₀ r₀ =>
    have eq : s(y,z) = e₀ := Finset.mem_singleton.mp gm
    subst e₀
    apply w.not_ge
    apply le_trans _ lt
    exact le_trans i.1 (Real.rpow_le_rpow_of_exponent_le P.one g₀)
  | group V =>
    obtain ⟨C,t,_,_⟩ := i _ gm
    obtain ⟨f,m,adj⟩ := t.beside
    exact r₁.conflict adj w (w.trans_le (t.least _ m))

lemma contains (h : Hard P y i) : ∃ z : H.verts, z.val = i ∧ q.tree.Adj y z := by
  let z : H.verts := ⟨i,(r₁.enclosed h).snd_mem⟩
  have u : p.U ≤ q.tree := r₁.scheme.forest ▸ r₁.scheme.below
  exact ⟨z,rfl,u (r₁.retained (z:=z) h)⟩

lemma absent (h : Marks P o σ) {y : H.verts}
    (z : ∀ v, ¬(flags σ).Adj y v) (i : Fin A.n) : ¬ Hard P y i := by
  intro d
  obtain ⟨v,rfl,g⟩ := r₁.contains d
  exact z _ ((h.test g).mpr d)
end View

end
end NewtonI.Coarse

