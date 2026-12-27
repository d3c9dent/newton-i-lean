import NewtonI.Seed.Table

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
variable {e : Edge A.n} {i : Ed q}
  {X : Sample A.n → Trial A} {E : Set (Sample A.n)} {δ : ℝ} {σ : Arc.Parameters}

variable {I J : Full A.n} {t : Pass bg h₀ H} {d : Badge A t}
variable {v₁ : TreeVolume.Times t.q} {e₁ : Sym2 t.J.verts}
open Specification (Route delta extra inverseTree inflate)
variable {y : Sample A.n} {U : Set (Pins.Times A.n)}
variable {r : Bid A t.q} {tm : Timer t}
variable {Z : Set (TreeVolume.Config (Ed t.q))} {z : TreeVolume.Config (Ed t.q)}
open Coarse
open FirstEquality (power)
open Specification (focus Core focus_meas slicePins combine project_combine PinsOut PinsIn extendIn)
variable {F : NewtonBackground} {J₀ : ℝ≥0∞}

variable {direct : Set (Ed t.q)}
lemma Model.size {Z : Set (TreeVolume.Config (Ed t.q))} (u : Model ch Mp C₀ C a t d r tm Q Z direct) :
    Fintype.card H.verts ≤ 101*blockCount A.n := by
  obtain ⟨_,_,r⟩ := u.price.atTime
  have a := card_limit r.selected ch.hc
  rw [CoulombR3.Section3.Coordinates.edge_count] at a
  have h : 3 ≤ (A.n:ℝ) := Q.P.sample
  have c := mul_le_mul_of_nonneg_right ch.hc1 (log_pos_of_three_le h).le
  have y : Real.log A.n ≤ blockCount A.n := Nat.le_ceil _
  have z : (1:ℝ) ≤ blockCount A.n := by exact_mod_cast one_le_blockCount h
  change (H.edgeSet.ncard:ℝ) ≤ 100*ch.c*Real.log A.n at a
  have l : H.edgeSet.ncard + 1 ≤ 101*blockCount A.n := by
    have : (H.edgeSet.ncard:ℝ) + 1 ≤ 101*blockCount A.n := by linarith only [c,y,z,a]
    exact_mod_cast this
  have := edge_v t
  have g := size_split t.span t.tree
  omega
open Specification (save)
variable (u : Model ch Mp C₀ C a t d r tm Q Z direct) (f : Quote F ch Mp C₀ a J₀)
include u f

lemma Model.byStamps (L : Inside t → ℝ≥0∞) :
    integrate (Tree.laws (fees Q ch a t direct)) (Z.indicator (clip t L ∘ focus t.J)) ≤
      (J₀ ^ Fintype.card H.verts)^2 * (power A.n (3*dg bg err/2 + ceiling bg) *
        ENNReal.ofReal (Counting.prob t.q.tree (blockCount A.n) (allowanceU bg Mp ch.B))) := by
  refine le_trans (b:=photoLaw Q ch a t direct Z * power A.n (ceiling bg)) ?_ ?_
  · rw [mul_comm]
    unfold integrate photoLaw
    rw [← setLIntegral_const,← lintegral_indicator u.meas]
    apply lintegral_mono
    intro z
    by_cases h : z ∈ Z
    · rw [indicator_of_mem h,indicator_of_mem h]
      exact min_le_right ..
    rw [indicator_of_notMem h,indicator_of_notMem h]
  refine (mul_le_mul_left (u.secondary f) _).trans_eq ?_
  rw [power_plus (show 0 < (A.n:ℝ) from Q.nn)]
  ac_rfl

lemma Model.both {L : Inside t → ℝ≥0∞} (m : Measurable L)
    (h : localCost Q ch a t L direct ≤ power A.n (target t)) :
    integrate (Tree.laws (fees Q ch a t direct)) (Z.indicator (clip t L ∘ focus t.J)) ≤
      marginal ch Mp J₀ t := by
  unfold marginal
  rcases le_total (power A.n (-save (level t) + target t)) (power A.n (3*dg bg err/2 + ceiling bg) *
    ENNReal.ofReal (Counting.prob t.q.tree (blockCount A.n) (allowanceU bg Mp ch.B))) with e|e
  · rw [min_eq_left e]
    refine (u.separate f (L:=clip t L) (m.min measurable_const)).trans
      ((mul_le_mul_right ((clip_pay Q ch a t L direct).trans h) _).trans ?_)
    rw [outsidePay,mul_assoc,← power_plus (show 0 < (A.n:ℝ) from Q.nn)]
    exact mul_le_mul_left (le_self_pow₀ (one_le_pow₀ f.one) (by decide)) _
  rw [min_eq_right e]
  exact u.byStamps f L

omit u f in
def Priced (ch : FixedChoice bg err h₀) (Mp : ℕ) (C₀ C a : ℝ)
    (t : Pass bg h₀ H) (d : Badge A t) (r : Bid A t.q) :=
  ∃ (tm : Timer t) (L : Inside t → ℝ≥0∞), Measurable L ∧ Major ch Mp C₀ C a t d r tm L ∧
    ∀ Q v, Window Q ch Mp t d v → Stop.Usable Q ch C₀ C →
      Coarse.PriceReady Q ch Mp C₀ (decode t) t.q.order.moves t.q ∅ (tags t) a →
        localCost Q ch a t L ≤ power A.n (target t)

end
end NewtonI.Seed

