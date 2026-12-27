import NewtonI.Singles.Incident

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

def barrier (t : Entry bg h₀ g H) (h : Ed t.q) := insert (t.turn.child h) (blocked t)

def stampFee (Q : Trial A) (ch : FixedChoice bg err h₀) (a δ : ℝ)
    (t : Entry bg h₀ g H) (h : Ed t.q) (u : Levels A.n) (i : Ed t.q) (j : Fin (blockCount A.n)) :=
  Tree.laws (feesAt Q ch a δ t h u) i (stamp A.T Q.P.sample j)

include b
lemma Plate.rate_stamp (small : ENNReal.ofReal ((mode u).cost A bg a (df bg err)) ≤ 1)
    (i : Ed t.q) : Tree.laws (feesAt Q ch a δ t h u) i univ ≤ ENNReal.ofReal (fixedMass ch a) := by
  by_cases hi : i = h
  · subst i
    exact b.price.trans (small.trans (ENNReal.one_le_ofReal.mpr (le_max_left ..)))
  rw [b.same _ hi]
  exact b.no_tax i

lemma Plate.off_barrier (i : Ed t.q) (a₁ : ¬erases (barrier t h) i.val)
    (j : Fin (blockCount A.n)) :
    stampFee Q ch a δ t h u i j ≤ (blockCount A.n:ℝ≥0∞)⁻¹ * rent ch a := by
  have ne : i ≠ h := by
    rintro rfl
    exact a₁ ⟨_,Finset.mem_insert_self ..,by rw [t.turn.names];simp⟩
  have g : ¬erases (blocked t) i.val := by
    rintro ⟨v,l,m⟩
    exact a₁ ⟨v,Finset.mem_insert_of_mem l,m⟩
  rw [stampFee,b.same i ne]
  exact b.single_stamp i g j

lemma Plate.all_stamps (small : ENNReal.ofReal ((mode u).cost A bg a (df bg err)) ≤ 1) (i : Ed t.q) : ∑ j, stampFee Q ch a δ t h u i j ≤ rent ch a := by
  let W := stamp A.T Q.P.sample
  have m (j) : MeasurableSet (W j) := stamp_meas (b.matched.2.1.symm ▸ bg.hT) _ j
  have dis : Pairwise (Disjoint on W) := by
    intro j k ne
    exact Set.disjoint_left.mpr fun x h g => ne (Eq.trans (Eq.symm h) g)
  unfold stampFee
  have J := measure_iUnion (μ:=Tree.laws (feesAt Q ch a δ t h u) i) dis m
  rw [tsum_fintype] at J
  rw [← J]
  exact (measure_mono (subset_univ _)).trans ((b.rate_stamp small i).trans
    (ENNReal.ofReal_le_ofReal (le_max_left ..)))

lemma Plate.stamps (small : ENNReal.ofReal ((mode u).cost A bg a (df bg err)) ≤ 1) :
    lawAt Q ch a δ t h u (⋃ r, Z r) ≤ (rent ch a ^ Fintype.card (Ed t.q) *
      ENNReal.ofReal (Counting.prob t.q.tree (blockCount A.n) (allowanceU bg Mp ch.B + 3))) *
      (boxFee bg h₀ C₀ * power A.n (3*dg bg err/2)) := by
  haveI := b.finite
  let J := Pins.variationCap ch.B (clockBudget bg Mp)
  let F := Counting.feasible t.q.tree (blockCount A.n) J
  let U := fun a : Counting.Tags t.q.tree (blockCount A.n) =>
    (univ.pi fun e => stamp A.T Q.P.sample (a e)) ×ˢ box bg h₀ C₀ A.n
  have sub : (⋃ r, Z r) ⊆ ⋃ a ∈ F, U a := by
    intro z hz
    obtain ⟨j,hz⟩ := mem_iUnion.mp hz
    obtain ⟨P,r⟩ := b.scene _ _ hz
    refine Set.mem_iUnion.mpr ⟨treeBins t.q Q.P.sample (observedTimes z.1),?_⟩
    exact Set.mem_iUnion.mpr ⟨r.flag.1.bins,fun _ _ => rfl,r.root b.cal b.matched⟩
  refine (measure_mono sub).trans ((measure_biUnion_finset_le ..).trans ?_)
  have hm : 0 < blockCount A.n := Nat.cast_pos.mp (blockCount_pos Q.P.sample)
  have hL : 2 * J + 3 * (barrier t h).card ≤ allowanceU bg Mp ch.B + 3 := by
    have w : ((blocked t).card:ℝ) ≤ 6 * (Gcut bg:ℝ) := by exact_mod_cast blocked_card t
    have j : ((barrier t h).card:ℝ) ≤ (blocked t).card + (1:ℝ) := by
      exact_mod_cast (Finset.card_insert_le (t.turn.child h) (blocked t))
    unfold allowanceU
    dsimp [J]
    linarith
  simp only [lawAt,U,Measure.prod_prod,Measure.pi_pi,box_volume,←Finset.sum_mul]
  exact mul_le_mul' (spread_bound _ _ hm hL (b.all_stamps small) b.off_barrier) le_rfl

end
end NewtonI.Singles
