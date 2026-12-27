import NewtonI.Singles.Gain
import NewtonI.Singles.Stamp

open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal Sym2
namespace NewtonI.Singles
open CoulombR3.Section1 CoulombR3.Section2 SimpleGraph CoulombR3.Section3
open NewtonI.Particles Physical Physical.Trial Timing
noncomputable section
set_option maxHeartbeats 320000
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
lemma union_cost {Y I : Type} [MeasurableSpace Y] [Fintype I]
    (μ : Measure Y) (W : I → Set Y) (R S L M U : ℝ≥0∞)
    (a : ∀ i, μ (W i) ≤ R*S) (m : (Fintype.card I:ℝ≥0∞) ≤ L)
    (k : R ≤ L*M) (d : S ≤ U) :
    μ (⋃ i, W i) ≤ L^2 * (U*M) := by
  have f : μ (⋃ i, W i) ≤ ∑ i : I, R*S := by
    rw [show (⋃ i, W i) = ⋃ i ∈ (Finset.univ : Finset I), W i by simp]
    exact (measure_biUnion_finset_le ..).trans (Finset.sum_le_sum fun i _ => a i)
  refine f.trans ?_
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  refine (mul_le_mul' m (mul_le_mul' k d)).trans_eq ?_
  rw [sq]
  ring

lemma pattern_count (t : Entry bg h₀ g H) :
    Fintype.card (Pattern t.q) = 2^Fintype.card (Ed t.q) := by simp [Pattern,Fintype.card_finset]

include b f

lemma Plate.reward (tube : Coarse.Single.TubeBudget bg err) :
    lawAt Q ch a δ t h u (⋃ r, Z r) ≤
      (J^Fintype.card H.verts)^2 *
      (ENNReal.ofReal ((mode u).cost A bg a (df bg err)) *
        power A.n (gain t u + 3*dg bg err/2)) := by
  rcases (⋃ r, Z r).eq_empty_or_nonempty with k|ne
  · rw [k,measure_empty]; exact bot_le
  by_cases small : freeRank t u
  · exact b.no_chord_needed f (.inl small)
  rcases (others t h).card.eq_zero_or_pos with zero|pos
  · have alone := alone_of_zero zero
    have chd : 0 < (omitted t.q).card := Nat.pos_of_ne_zero fun z =>
      small (b.small_rank ne alone z)
    have price₁ : Coarse.price (fixedMass ch a) 0 A.n H.edgeSet.ncard 1 0 ≤
        J^Fintype.card H.verts * power A.n (gain t u + 3*dg bg err/2) := by
      refine mul_le_mul' (f.full t f.rough) (power_le (show 1 ≤ (A.n:ℝ) from Q.one) ?_)
      rw [gain,ite_eq_right small]
      simp only [Nat.cast_zero,Nat.cast_one,mul_zero,mul_one,zero_sub]
      exact le_add_of_nonneg_right (by have := dg_pos bg h₀;positivity)
    have count : (Fintype.card (Pattern t.q):ℝ≥0∞) ≤ J^Fintype.card H.verts := by
      rw [pattern_count,Nat.cast_pow,Nat.cast_ofNat]
      exact f.edges t f.two
    exact union_cost _ Z _ _ _ _ _ (b.chord tube alone chd) count price₁ b.price
  exact b.no_chord_needed f (.inr pos)

lemma Plate.secondary (small : ENNReal.ofReal ((mode u).cost A bg a (df bg err)) ≤ 1) :
    lawAt Q ch a δ t h u (⋃ r, Z r) ≤ (J ^ Fintype.card H.verts)^2 *
      (power A.n (3*dg bg err/2) *
        ENNReal.ofReal (Counting.prob t.q.tree (blockCount A.n) (allowanceU bg Mp ch.B + 3))) := by
  refine (b.stamps small).trans ((mul_le_mul' (mul_le_mul' (f.edges t f.bin) le_rfl)
    (mul_le_mul' (f.fixed t f.root) le_rfl)).trans_eq ?_)
  rw [sq]
  ring

end
end NewtonI.Singles




