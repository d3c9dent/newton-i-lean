import NewtonI.Tree.Diameter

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
variable {S : Set (Phases H.verts)} {pay price : Phases H.verts → ℝ≥0∞}
  {g : Phases (Ed q) × PhasePoint → ℝ≥0∞}

/-- Section 6.6 on a slice with the outside initial sample and the tree
times fixed. No measurable enumeration of histories is used. -/
theorem oriented (c : Scheme bg h₀ p q x d) (h : Restore.Equipped bg ch Mp C₀ A.n)
    (m : Matches bg A A.n) (hs : MeasurableSet S) (hp : Measurable pay) (hg : Measurable g)
    (live : ∀ z ∈ S, ∃ P : Trial A, P.P.x = fill a₀ z ∧
      SceneData P ch Mp C₀ G B p l q v t₀ w ∧ anchorsFit o use v (lay p l q v t₀) ∧
      ∀ y, MatchesPins o x use v (lay p l q v t₀) (rad H d) P y → pay z ≤ g y) :
    (∫⁻ z in S, pay z) ≤ spreadLoss bg Mp ch.B * ∫⁻ y, g y ∂(volume.prod volume) := by
  rcases S.eq_empty_or_nonempty with u|⟨z,hz⟩
  · simp [u]
  obtain ⟨P,_,a,_⟩ := live z hz
  obtain ⟨r⟩ := c.rows
  let L := lay p l q v t₀
  let s := rad H d
  let f := NewtonI.Coordinates.measure L a₀
  have reg : InvertibleOn f S := by
    have t := p_coordinates_ordinary h.toTuned m a₀ p l (pad q v) t₀ w
    have subset : S ⊆ face a₀ H (fun P => Ready P ch Mp C₀ p l (pad q v) t₀ ∧
        Records P bg p w) := by
      intro y hy
      obtain ⟨Q,b,e,_⟩ := live _ hy
      exact ⟨Q,⟨e.ready,e.records⟩,b⟩
    exact ⟨t.1.mono subset,fun y hy => t.2 _ (subset hy)⟩
  let e := TreeVolume.split q x
  let R := fun z j => ∃ Q : Trial A, Q.P.x = fill a₀ z ∧
    SceneData Q ch Mp C₀ G B p l q v t₀ w ∧ CellsOf o r s v Q j ∧
    ∀ y, PartialPins o r v L s Q y → pay z ≤ g (decode o r use v y)
  have a := (decode_preserves o r use v).comp ((preserves q x).symm e)
  rw [← a.lintegral_comp hg]
  have pos : 0 < s := Real.rpow_pos_of_pos P.nn _
  refine kernel (L:=lengthLoss bg Mp ch.B) (f:=f) (h:=fun y => g (decode o r use v (e.symm y)))
    e (preserves q x) hs hp (hg.comp a.measurable) reg.1 reg.2 pos
    (r.number c.sound c.within) R ?_ ?_ ?_
  · intro y hy
    obtain ⟨Q,b,a,fit,bnd⟩ := live _ hy
    exact ⟨_,Q,b,a,(fun _ => rfl : CellsOf o r s v Q (fun i => cell s (actual o v Q (r.bridge i)))),
      fun _ hy => bnd _ (related c a.ready hy fit)⟩
  · rintro y _ y' _ eq j ⟨Q,b,a,k,_⟩ ⟨Q',b',a',k',_⟩
    exact diameter c h m a a' b b' eq k k'
  rintro y _ j ⟨Q,b,a,k,pay₀⟩ z hz
  let z₁ := e.symm ((e (f y)).1,z)
  have back : e z₁ = ((e (f y)).1,z) := e.apply_symm_apply _
  apply pay₀ z₁
  constructor
  · intro i u
    have eq₀ : z₁ i = f y i :=
      congrFun (congrArg Prod.fst back) (⟨i,u⟩ : TreeVolume.Fixed q x)
    exact eq₀.trans (Restore.read_eq b a.fit i)
  intro u
  have eq₀ : z₁ u.val = z u := congrFun (congrArg Prod.snd back) u
  exact (congrArg (cell s) eq₀).trans ((hz u).trans (k u).symm)
end
end NewtonI.Tree
