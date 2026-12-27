import NewtonI.Descent.Outer
import NewtonI.Descent.Sum

open Filter Set Function MeasureTheory Metric
open scoped Topology ENNReal NNReal Classical Sym2
open CoulombR3.Section1
namespace NewtonI.Descent
open Particles
noncomputable section
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 90000
variable {N m q p M a b c K B d : ℝ}

open Physical Trial Passage
variable {A : Cover.Family} {R : Trial A} {bg : Background} {e : Edge A.n} {t : ℝ}
open Timing SimpleGraph CoulombR3.Section3.Coordinates
open NewtonI.Coordinates
variable {S : Finset (Edge A.n)} {err C₀ : ℝ} {h : 0 < err} {ch : FixedChoice bg err h}
  {Mp : ℕ} {Q D T : S → ℝ} {I : NewtonBackground}

def atLimit (A : Cover.Family) (ch : FixedChoice bg err h) (C₀ : ℝ) : Set (State A.n) :=
  realized fun R : Trial A => PrefixOK R ch C₀ ∧
    dg bg err * Real.log R.N ≤ ∑ e, R.penalty C₀ e

lemma union_price {X Y : Type} [MeasurableSpace X] (μ : Measure X)
    {U : Set X} {s : Finset Y} (f : Y → Set X) (p : Y → ℝ≥0∞)
    (cover : ∀ x ∈ U, ∃ y ∈ s, x ∈ f y) (bill : ∀ y ∈ s, μ (f y) ≤ p y) :
    μ U ≤ ∑ y ∈ s, p y :=
  (measure_mono (show U ⊆ ⋃ y ∈ s, f y from fun x h => by
    obtain ⟨i,hi,v⟩ := cover x h
    exact mem_iUnion₂.mpr ⟨i,hi,v⟩)).trans ((measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum bill))

lemma aggregate_bill (I : NewtonBackground) (s : Tuned bg ch Mp C₀ A.n)
    (hm : Matches bg A A.n) (l : 1 ≤ Real.log A.n)
    (w : SparseWindow bg (span (dg bg err)) (pinParam bg 0).chi A.n) :
    product I.seedLaw A.n (atLimit A ch C₀) ≤ bill I bg C₀ (dg bg err) A.n := by
  let N := (A.n:ℝ)
  let r := dg bg err
  let choices := fun (S : Finset (Edge A.n)) =>
    (Fintype.piFinset (fun _ : S => bands N r)).filter (heavy N r)
  let P := fun (S : Finset (Edge A.n)) (z : S → Band) (k : S → ℕ) =>
    {x | (S.card:ℝ) ≤ span r * Real.log N ∧
      x ∈ realized (A:=A) (visited ch C₀ S (speed ∘ z) (depth C₀ ∘ z) (times bg N C₀ z k))}
  let W := fun S z => {x | ∃ k ∈ sizes bg N C₀ z, x ∈ P S z k}
  let Y := fun S => {x | ∃ z ∈ choices S, x ∈ W S z}
  unfold bill
  refine union_price _ Y _ ?_ ?_
  · rintro x ⟨R,⟨a,j⟩,e⟩
    obtain ⟨S,sz,z,b,heavy,k,m,v⟩ := extract_visits a s hm l j
    exact ⟨S,Finset.mem_powerset.mpr (Finset.subset_univ _),z,Finset.mem_filter.mpr ⟨b,heavy⟩,
      k,m,sz,R,⟨a,v⟩,e⟩
  intro S _
  refine union_price _ (W S) _ (fun _ hz => hz) ?_
  intro z _
  refine union_price _ (P S z) _ (fun _ hz => hz) ?_
  intro k _
  rcases (P S z k).eq_empty_or_nonempty with e|⟨_,sz,_⟩
  · rw [e,measure_empty]; exact bot_le
  have hr : 0 ≤ span (dg bg err) := by unfold span; linarith [dg_pos bg h]
  refine (measure_mono (show P S z k ⊆ realized (A:=A) (visited ch C₀ S
    (speed ∘ z) (depth C₀ ∘ z) (times bg N C₀ z k)) from fun _ h => h.2)).trans ?_
  rw [cost,Fintype.card_coe]
  exact visit_outer I s hm hr w sz

theorem aggregate_bound (I : NewtonBackground) (s : Tuned bg ch Mp C₀ A.n)
    (hm : Matches bg A A.n) (l : 1 ≤ Real.log A.n)
    (w : SparseWindow bg (span (dg bg err)) (pinParam bg 0).chi A.n)
    (hc : threshold I bg (dg bg err) ≤ C₀) :
    product I.seedLaw A.n (atLimit A ch C₀) ≤ 2 * ENNReal.ofReal ((A.n:ℝ)^(-dg bg err/4)) := by
  have hn : 0 < (A.n:ℝ) := by
    by_contra! b
    rw [le_antisymm b (Nat.cast_nonneg _), Real.log_zero] at l
    norm_num at l
  exact (aggregate_bill I s hm l w).trans (bill_bound hn l (dg_pos bg h) hc)
end
end NewtonI.Descent

