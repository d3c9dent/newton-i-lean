import NewtonI.Tree.Terms

open Filter Set Function MeasureTheory Metric
open scoped Topology ENNReal NNReal Classical Sym2 ContDiff
open CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section3
namespace NewtonI.Tree
noncomputable section
set_option maxHeartbeats 1900000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 5500
set_option synthInstance.maxHeartbeats 95000
open NewtonI.Particles Physical Physical.Trial
open CoulombR3.Section3.Coordinates
open NewtonI.Coordinates SimpleGraph PinMoment Physical.PinLedger Physical.SyncPin Timing
open CoulombR3.Section3.Coordinates.Range
open Sync Reduction.Blocks Replay TreeVolume
variable {A : Cover.Family} {P Q : Trial A}
  {bg : Background} {err C₀ : ℝ} {h₀ : 0 < err} {ch : FixedChoice bg err h₀}
  {Mp : ℕ} {H : Full A.n} {p : PinLedger.Plan H} {q : Branch H}
  {l : List (Replay.Move H.verts)} {u : PairId A.n → ℝ} {t₀ : H.verts → ℝ}
  {x y z : H.verts} {d s C : ℝ} {L : Layout H.verts}
  {v : Times q} {o : Orientation q} {r : TreeVolume.Rows q x} {use : Set (Ed q)}
  {j : Extra q x → Cell} {a₀ : CoulombR3.Section2.Particles.State A.n}
  {z₀ z₁ : Phases H.verts} {w : FixedLabels p}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.fine Pins.Powers.levels Sync.size
attribute [local instance high] Replay.liveEq

variable {G B : ℝ}
open Restoration (castPin)

lemma align (g : Scheme bg h₀ p q x d) (o : Orientation q) (r : TreeVolume.Rows q x) (e : Ed q)
    (f : e.val ∈ q.order.forest.edgeSet) (a : L.parent = q.order.blank.parent)
    (y : PartialPins o r v L s P z₀) :
    let j := r.row e
    (if j = o.child e then z₀ j else -z₀ j) =
      castPin (L.clock j) (pointAt (H:=H) P (o.child e) (o.father e) (L.anchor j)) := by
  intro j
  unfold j
  rcases r.flip g.sound o f with ⟨h,t⟩|⟨h,t⟩
  · have p : L.parent (o.child e) = some (o.father e) := by rw [a]; exact t
    rw [h,ite_eq_left rfl,y.equal _ (Or.inr (by simp [t]))]
    unfold Restore.observed
    rw [L.child p]; rfl
  have p : L.parent (o.father e) = some (o.child e) := by rw [a]; exact t
  have n : o.father e ≠ o.child e := (g.sound.blank.adj t).ne.symm
  rw [h,ite_eq_right n,y.equal _ (Or.inr (by simp [t]))]
  change -castPin (L.clock _) (L.row _ _) = _
  rw [L.child p,← neg_sub,cast_neg]; rfl


lemma clock_agree (g : Scheme bg h₀ p q x d) (o : Orientation q) (r : TreeVolume.Rows q x) (e : Ed q)
    (f : e.val ∈ q.order.forest.edgeSet) (a : L.parent = q.order.blank.parent)
    (b : CoulombR3.Section3.Coordinates.Tree.Basis L p.U p.M p.z (pad q v) t₀) :
    if e.val ∈ q.order.R.edgeSet then
      L.clock (r.row e) = L.anchor (o.child e)
    else L.clock (r.row e) = v e := by
  have time : pad q v s((o.child e).val,(o.father e).val) = v e := by
    rw [← pad_at v e]
    congr 1
    unfold TreeVolume.label; rw [o.names]; rfl
  split
  · rename_i mem
    rw [o.names,g.pair] at mem
    have m : p.M.Adj (o.child e) (o.father e) := mem
    rcases r.flip g.sound o f with ⟨ll,par⟩|⟨ll,par⟩
    · rw [ll]; exact (b.pair_time (by rw [a]; exact par) m).trans (b.same m).symm
    rw [ll]; exact b.pair_time (by rw [a]; exact par) m.symm
  rename_i mem
  rw [o.names,g.pair] at mem
  have m : ¬ p.M.Adj (o.child e) (o.father e) := mem
  rcases r.flip g.sound o f with ⟨ll,par⟩|⟨ll,par⟩
  · rw [ll]; exact (b.other (by rw [a]; exact par) m).trans ((congrArg (pad q v) Sym2.eq_swap).trans time)
  rw [ll]; exact (b.other (by rw [a]; exact par) (fun t => m t.symm)).trans time


end
end NewtonI.Tree
