import NewtonI.Tree.Align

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

lemma root_phase (g : Scheme bg h₀ p q x d) (a : Ready P ch Mp C₀ p l (pad q v) t₀)
    (i : H.verts) (t : q.order.blank.parent i = none) :
    let L := lay p l q v t₀
    Restore.observed P L i = P.P.z (L.anchor i) i := by
  intro L
  have b := a.script.basis (u:=pad q v) (t₀:=t₀)
  have eq : L.parent i = none := by rw [show L.parent = _ from g.parent]; exact t
  have z : 0 ≤ roots p l (pad q v) t₀ i := by
    unfold roots setRoot
    cases lock (NewtonI.Coordinates.blank p) p.M l i with
    | none => exact (a.start i (b.root_iff.mp eq)).1
    | some e => exact le_max_right .. 
  have pos : 0 ≤ L.clock i := (b.root_time eq).symm ▸ z
  unfold Restore.observed
  rw [L.root eq,cast_zero _ pos]

lemma related (g : Scheme bg h₀ p q x d) (a : Ready P ch Mp C₀ p l (pad q v) t₀)
    (z : PartialPins o r v (lay p l q v t₀) s P z₀)
    (fit : anchorsFit o use v (lay p l q v t₀)) :
    MatchesPins o x use v (lay p l q v t₀) s P (decode o r use v z₀) := by
  let L := lay p l q v t₀
  constructor
  · exact (z.equal x (.inl rfl)).trans (root_phase g a x r.start)
  · intro e he
    have cl := clock_agree g o r e he (g.parent (l:=l) (u:=pad q v) (t₀:=t₀)) a.script.basis
    have eq := align g o r e he g.parent z
    change adjust o r use v e (z₀ (r.row e)) = _
    simp only [adjust,ite_eq_right (show ¬lost q e from not_not.mpr he),eq]
    unfold pinData
    by_cases h : e.val ∈ q.order.R.edgeSet
    · rw [ite_eq_left h] at cl
      have pos : 0 ≤ L.anchor (o.child e) := le_max_right ..
      have same : L.anchor (r.row e) = L.anchor (o.child e) := by
        unfold Layout.anchor
        change L.clock (r.row e) = L.anchor (o.child e) at cl
        rw [cl,max_eq_left pos]; rfl
      rw [cl,cast_zero _ pos,same]
      by_cases u : e ∈ use
      · simp only [L,u,h,↓reduceIte,not_true_eq_false,true_and,fit _ u h]
        rfl
      simp [u,h,L]
    rw [ite_eq_right h] at cl
    simp only [h,false_and,↓reduceIte,Layout.anchor,cl]
    rfl
  intro e h
  obtain ⟨j,rfl⟩ := r.surj g.sound e h
  change cell s (adjust o r use v (r.bridge j) (z₀ (r.row _))) = _
  rw [adjust,ite_eq_left h,r.at_bridge]
  exact z.apart j


end
end NewtonI.Tree

