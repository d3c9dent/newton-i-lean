import NewtonI.Seed.Chord
import NewtonI.Seed.Clock
import NewtonI.Plain.Model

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

variable {I J : Full A.n} {t : Pass bg h₀ H} {d : Badge A t}
variable {v₁ : TreeVolume.Times t.q} {e₁ : Sym2 t.J.verts}
open Specification (Route delta extra inverseTree inflate)
variable {y : Sample A.n} {U : Set (Pins.Times A.n)} {b : ℝ≥0∞}
variable {r : Bid A t.q} {tm : Timer t}
variable {Z : Set (TreeVolume.Config (Ed t.q))} {z : TreeVolume.Config (Ed t.q)}
open Coarse
open FirstEquality (power)
open Specification (focus Core focus_meas slicePins combine project_combine PinsOut PinsIn extendIn)

structure Model (ch : FixedChoice bg err h₀) (Mp : ℕ) (C₀ C a : ℝ)
    (t : Pass bg h₀ H) (d : Badge A t) (r : Bid A t.q) (tm : Timer t) (Q : Trial A)
    (Z : Set (TreeVolume.Config (Ed t.q))) (direct : Set (Ed t.q) := ∅) : Prop where
  cal : Calibrated ch Mp C₀ a A.n
  matched : Physical.Matches bg A A.n
  stage : ∃ S : VP.NewtonSolution a bg.T, A.D.B = S.base ∧ Nonempty (Installed ch C₀ S A.n)
  price : PriceReady Q ch Mp C₀ (decode t) t.q.order.moves t.q direct (tagsFor t direct) a
  meas : MeasurableSet Z
  live : ∀ z ∈ Z, ∃ P, Picture P ch Mp C₀ C a t d r tm z direct
  internal : ∀ j ∈ direct, j.val ∈ t.J.edgeSet
  reg : ∃ v : TreeVolume.Times t.q, Window Q ch Mp t d v

variable {direct : Set (Ed t.q)} (u : Model ch Mp C₀ C a t d r tm Q Z direct)
include u

lemma Model.gains : Gains ch Mp C₀ (decode t) t.q.order.moves t.turn t.origin direct (tagsFor t direct) a (rate bg t.cut) t.tree
    (Tree.laws (fees Q ch a t direct)) := by
  obtain ⟨S,h,⟨i⟩⟩ := u.stage
  exact i.gains u.cal u.matched h (scheme t) t.away u.price Q

lemma Model.control : LawBounds A bg (priceData A bg ch a) t.q (tagsFor t direct) (fees Q ch a t direct) := by
  obtain ⟨_,_,b⟩ := u.price.atTime
  exact price_control Q b.toPrefixOK u.matched u.price.back (rate_band bg t.cut) u.cal.room₀ t.q (tagsFor t direct)

lemma Model.rate (i : Ed t.q) :
    Tree.laws (fees Q ch a t direct) i univ ≤ ENNReal.ofReal (fixedMass ch a) *
      (if i ∈ tagsFor t direct then power A.n (-(1/2:ℝ)) else 1) := by
  apply (u.control i).mass.trans
  have b := u.matched
  have eq : (priceData A bg ch a).T = bg.T := b.2.1
  unfold massLimit
  split_ifs with l
  · refine le_trans (b:=power A.n (-(1/2:ℝ))) ?_ (le_mul_of_one_le_left' ?_)
    · exact power_le Q.one (by linarith [nu_short bg])
    · exact ENNReal.one_le_ofReal.mpr (le_max_left ..)
  · rw [mul_one,eq]
    exact ENNReal.ofReal_le_ofReal ((le_max_right ..).trans (le_max_right ..))
  · rw [mul_one,eq,Physical.Prefix.profileConst,b.2.1,b.2.2.1]
    exact ENNReal.ofReal_le_ofReal ((le_max_left ..).trans (le_max_right ..))

lemma Model.no_tax (i : Ed t.q) :
    Tree.laws (fees Q ch a t direct) i univ ≤ ENNReal.ofReal (fixedMass ch a) := by
  refine (u.rate i).trans (mul_le_of_le_one_right' ?_)
  split
  · exact ENNReal.ofReal_le_one.mpr (Real.rpow_le_one_of_one_le_of_nonpos Q.one (by norm_num))
  exact le_rfl

lemma Model.finite (i : Ed t.q) : IsFiniteMeasure (Tree.laws (fees Q ch a t direct) i) :=
  ⟨lt_of_le_of_lt (u.no_tax i) ENNReal.ofReal_lt_top⟩

lemma Model.frozen (h : 0 < (extra t.q t.J).card) (z : PhasePoint) (a₁ : PinsIn t.q t.J) :
    (Measure.pi fun y => Tree.laws (fees Q ch a t direct) (freeEdge t.tree t.origin t.stay y))
      (slicePins t.tree t.turn t.origin Z z a₁) ≤
      Coarse.price (fixedMass ch a) (nu bg) A.n H.edgeSet.ncard 1 (Gcut bg) := by
  by_cases ne : Z.Nonempty
  · obtain ⟨z₀,hz₀⟩ := ne
    obtain ⟨P,r₀⟩ := u.live z₀ hz₀
    let s := dial tm (combine t.tree t.turn t.origin (a₁,(0 : PinsOut t.J)))
    refine (u.gains.frozen t.stay r₀.guard.1 (extendIn a₁) z s _ ?_).2
    intro w hw
    have eq : dial tm (combine t.tree t.turn t.origin (a₁,w)) = s := dial_inner tm _ _ _
    obtain ⟨Q₁,g⟩ := u.live (combine t.tree t.turn t.origin (a₁,w),z) hw
    exact ⟨Q₁,_,⟨g.seen.ready,g.seen.centered,g.seen.back,g.seen.eq,g.seen.time.trans eq⟩,
      g.reg.chord g.guard.grown h⟩
  rw [Set.not_nonempty_iff_eq_empty.mp ne]
  simp [slicePins]

end
end NewtonI.Seed



