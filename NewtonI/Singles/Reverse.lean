import NewtonI.Singles.Hit

open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal Sym2
namespace NewtonI.Singles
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
open Pair Weights Passage NewtonI.Plain
open scoped NewtonI.Descent
variable {e f : Edge A.n} {z : Sym2 (Fin A.n)} {i : Ed q}
  {X : Sample A.n → Trial A} {E : Set (Sample A.n)} {δ : ℝ} {σ : Arc.Parameters}

/-- Last level crossing as a first minimum after time reversal. -/
def gap (P : Trial A) (e : Edge A.n) (t : ℝ) :=
  |P.P.r e.l e.r (-t) - 2*P.G.p e|

def beginAt (P : Trial A) (e : Edge A.n) :=
  -Pins.firstMin (-(P.G.τ e)) 0 (gap P e)

lemma flip_in (P : Trial A) (e : Edge A.n) {t : ℝ} (h : t ∈ Icc (-(P.G.τ e)) 0) :
    -t ∈ P.P.J :=
  ⟨neg_nonneg.mpr h.2,(neg_le.mp h.1).trans (P.G.nearest e).2⟩

lemma gap_cont (P : Trial A) (e : Edge A.n) :
    ContinuousOn (gap P e) (Icc (-(P.G.τ e)) 0) :=
  ((((P.P.cy e.l e.r).norm.comp (continuousOn_id.neg)
    (fun _ h => flip_in P e h)).sub continuousOn_const).abs)

lemma begin_eq (s : P.Stopped) (hd : P.deep e) :
    beginAt P e = P.traverseStart s hd := by
  obtain ⟨a,b,r,_⟩ := P.traverseStart_spec s hd
  rw [P.arc_tau] at a r
  rw [P.arc_r,P.arc_p] at b r
  let m := Pins.firstMin (-(P.G.τ e)) 0 (gap P e)
  have d := Pins.firstMin_spec (neg_nonpos.mpr (P.G.nearest e).1) (gap_cont P e)
  have z : gap P e (-(P.traverseStart s hd)) = 0 := by
    unfold gap
    rw [neg_neg]
    exact abs_eq_zero.mpr (sub_eq_zero.mpr b)
  have y : -(P.traverseStart s hd) ∈ Icc (-(P.G.τ e)) 0 :=
    ⟨neg_le_neg a.2,neg_nonpos.mpr a.1⟩
  have t : m ≤ -(P.traverseStart s hd) := d.2 ⟨y,fun j _ => z.le.trans (abs_nonneg _)⟩
  have k : gap P e m = 0 := le_antisymm ((d.1.2 _ y).trans z.le) (abs_nonneg _)
  change -m = _
  apply le_antisymm _ (le_neg.mpr t)
  by_contra! ht
  have l : -m ≤ P.G.τ e := neg_le.mp d.1.1.1
  exact (r _ ⟨ht,l⟩).ne (sub_eq_zero.mp (abs_eq_zero.mp k))

variable {Y : Type} [MeasurableSpace Y] {R : Y → Trial A} {q₀ : Settings}

lemma beginB (b : Stop.Known R q₀ σ) (e : Edge A.n) :
    Measurable (fun x => beginAt (R x) e) := by
  apply Measurable.neg
  refine firstMin_meas (f:=fun x => gap (R x) e) (b.minimumTime e).neg measurable_const
    (fun x => neg_nonpos.mpr ((R x).G.nearest e).1) (fun x => gap_cont _ _) ?_
  intro t mt h
  exact ((b.radius e.l e.r mt.neg (fun x => flip_in (R x) e (h x))).sub
    (measurable_const.mul (b.least e))).abs

end
end NewtonI.Singles
