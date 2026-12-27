import NewtonI.Singles.Reward
import NewtonI.Singles.Limit
import NewtonI.Plain.Table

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
open Pair hiding power
open Weights Passage NewtonI.Plain
open scoped NewtonI.Descent
variable {e : Edge A.n} {z : Sym2 (Fin A.n)} {i : Ed q}
  {X : Sample A.n → Trial A} {E : Set (Sample A.n)} {δ : ℝ} {σ : Arc.Parameters}

variable {t : Entry bg h₀ g H} {d : Badge A t} {h : Ed t.q} {u : Levels A.n}
  {x : TreeVolume.Times t.q} {Y : Type} [MeasurableSpace Y] {R : Y → Trial A} {q₀ : Settings}
open Coarse
open FirstEquality (power)
variable {Z : Pattern t.q → Set (TreeVolume.Config (Ed t.q))}
variable (b : Plate ch Mp C₀ C a δ t d h u Q Z)
variable {J : ℝ≥0∞} (f : Plain.Quote A.D.B ch Mp C₀ a J)

def marginal (ch : FixedChoice bg err h₀) (Mp : ℕ) (J : ℝ≥0∞) (t : Entry bg h₀ g H)
    (u : Levels A.n) :=
  (J^Fintype.card H.verts)^2 * min (power A.n (chargeExp bg err u + (gain t u + 3*dg bg err/2)))
    (power A.n (3*dg bg err/2) *
      ENNReal.ofReal (Counting.prob t.q.tree (blockCount A.n) (allowanceU bg Mp ch.B + 3)))

include b f in
lemma Plate.spend (al : Allow ch a A.n) (coins : Coins bg err a A.n)
    (m : A.b = (qChoice bg err h₀).b A.n) :
    lawAt Q ch a δ t h u (⋃ r, Z r) ≤ marginal ch Mp J t u := by
  unfold marginal
  rcases le_total (power A.n (chargeExp bg err u + (gain t u + 3*dg bg err/2)))
      (power A.n (3*dg bg err/2) *
        ENNReal.ofReal (Counting.prob t.q.tree (blockCount A.n) (allowanceU bg Mp ch.B + 3))) with e|e
  · rw [min_eq_left e,power_plus (show 0 < (A.n:ℝ) from Q.nn)]
    exact (b.reward f al.t).trans (mul_le_mul' le_rfl (mul_le_mul' (coins.expense b.matched m u) le_rfl))
  rw [min_eq_right e]
  exact b.secondary f (coins.small b.matched m u)

include b in
lemma Plate.size :
    Fintype.card H.verts ≤ 101*blockCount A.n := by
  obtain ⟨_,_,r⟩ := b.ready.atTime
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
  rw [←edge_v t]
  have g := size_split t.span t.tree
  clear * - g l
  omega

def principal (J : ℝ≥0∞) := J * basePrice J

lemma principal_finite {F : NewtonBackground} (f : Plain.Quote F ch Mp C₀ a J) :
    0 < (principal J).toReal ∧ principal J ≠ ⊤ := by
  have p : 0 < J := zero_lt_one.trans_le f.one
  have k := ENNReal.mul_ne_top f.fin (price_finite f).2
  exact ⟨ENNReal.toReal_pos (mul_ne_zero p.ne' (pow_ne_zero 7 p.ne')) k,k⟩

include f in
lemma sources (t : Entry bg h₀ g H) :
    (Fintype.card (Ed t.q):ℝ≥0∞) ≤ J ^ Fintype.card H.verts := by
  have z (i : ℕ) : (i:ℝ≥0∞) ≤ 2^i := by exact_mod_cast (Nat.lt_two_pow_self (n:=i)).le
  exact (z _).trans (f.edges t f.two)

end
end NewtonI.Singles

