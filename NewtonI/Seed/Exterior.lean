import NewtonI.Seed.Model
import NewtonI.Seed.Quote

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
variable {y : Sample A.n} {U : Set (Pins.Times A.n)} {b : ℝ≥0∞}
variable {r : Bid A t.q} {tm : Timer t}
variable {Z : Set (TreeVolume.Config (Ed t.q))} {z : TreeVolume.Config (Ed t.q)}
open Coarse
open FirstEquality (power)
open Specification (focus Core focus_meas slicePins combine project_combine PinsOut PinsIn extendIn)
variable {F : NewtonBackground} {J₀ : ℝ≥0∞}

open Specification (save externalMarks discount join_fee)
abbrev outsidePay (J₀ : ℝ≥0∞) (t : Pass bg h₀ H) :=
  J₀ ^ Fintype.card H.verts * power A.n (-save (level t))

abbrev idx (t : Pass bg h₀ H) := freeEdge t.tree t.origin t.stay

lemma mark_rebate (t : Pass bg h₀ H) {direct : Set (Ed t.q)}
    (locality : ∀ j ∈ direct, j.val ∈ t.J.edgeSet) (h : ¬0 < (extra t.q t.J).card) :
    -(1/2:ℝ)*taxes (tagsFor t direct) (idx t) ≤ -save (level t) := by
  unfold save
  split
  · exact mul_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity) |>.trans (by simp)
  rename_i g
  have p : 0 < externalMarks t.J t.F := by unfold level delta at g; omega
  have z : 0 < taxes (tagsFor t direct) (idx t) :=
    discount t.tree t.held t.away t.stay t.kept locality p
  have one : 1 ≤ (taxes (tagsFor t direct) (idx t):ℝ) := by exact_mod_cast z
  norm_num [roughD0]; linarith

variable {direct : Set (Ed t.q)} (u : Model ch Mp C₀ C a t d r tm Q Z direct) (f : Quote F ch Mp C₀ a J₀)
include u f

lemma Model.light :
    (Measure.pi fun y => Tree.laws (fees Q ch a t direct) (idx t y)) univ ≤
      J₀ ^ Fintype.card H.verts * power A.n (-(1/2:ℝ)*taxes (tagsFor t direct) (idx t)) := by
  have := u.finite
  rw [Measure.pi_univ]
  refine (Finset.prod_le_prod (fun i _ => u.rate (idx t i))).trans ?_
  rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,← Finset.prod_filter,
    Finset.prod_const,← power_times]
  apply mul_le_mul_left
  have e := Fintype.card_le_of_injective _ (free_inj t.tree t.away t.stay)
  exact (pow_le_pow_left' f.mass _).trans
    (pow_le_pow_right₀ f.one (e.trans (by have := edge_v t;omega)))

lemma Model.outsidepay (z : PhasePoint) (a₁ : PinsIn t.q t.J) :
    (Measure.pi fun y => Tree.laws (fees Q ch a t direct) (idx t y))
      (slicePins t.tree t.turn t.origin Z z a₁) ≤ outsidePay J₀ t := by
  by_cases m : 0 < (extra t.q t.J).card
  · refine (u.frozen m z a₁).trans (mul_le_mul' (full f t f.rough) (power_le
      (show 1 ≤ (A.n:ℝ) from Q.one) ?_))
    rw [Nat.cast_one,mul_one,save,ite_eq_right (show level t ≠ 0 by unfold level delta;omega)]
    linarith only [nu_exterior bg]
  exact (measure_mono (subset_univ _)).trans ((u.light f).trans
    (mul_le_mul_right (power_le (show 1 ≤ (A.n:ℝ) from Q.one) (mark_rebate t u.internal m)) _))

def localCost (Q : Trial A) (ch : FixedChoice bg err h₀) (a : ℝ)
    (t : Pass bg h₀ H) (F : Inside t → ℝ≥0∞) (direct : Set (Ed t.q) := ∅) :=
  integrate (fun e : Core t.q t.J => Tree.laws (fees Q ch a t direct) e.val) F

theorem Model.separate {L : Inside t → ℝ≥0∞} (m : Measurable L) :
    integrate (Tree.laws (fees Q ch a t direct)) (Z.indicator (L ∘ focus t.J)) ≤
      outsidePay J₀ t * localCost Q ch a t L direct := by
  have := u.finite
  exact join_fee t.held t.away t.stay _ u.meas m (u.outsidepay f)

end
end NewtonI.Seed

