import NewtonI.Seed.Incident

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

abbrev photoLaw (Q : Trial A) (ch : FixedChoice bg err h₀) (a : ℝ)
    (t : Pass bg h₀ H) (direct : Set (Ed t.q)) :=
  (Measure.pi (Tree.laws (fees Q ch a t direct))).prod (volume : Measure PhasePoint)

def labelsFee (Q : Trial A) (ch : FixedChoice bg err h₀) (a : ℝ)
    (t : Pass bg h₀ H) (direct : Set (Ed t.q)) (i : Ed t.q) (j : Fin (blockCount A.n)) :=
  Tree.laws (fees Q ch a t direct) i (stamp A.T Q.P.sample j)
variable {direct : Set (Ed t.q)} (u : Model ch Mp C₀ C a t d r tm Q Z direct)
include u

lemma Model.single_stamp (i : Ed t.q) (h : ¬erases (blocked t) i.val) (j : Fin (blockCount A.n)) :
    labelsFee Q ch a t direct i j ≤ (blockCount A.n:ℝ≥0∞)⁻¹ * Plain.rent ch a := by
  obtain ⟨_,_,r⟩ := u.price.atTime
  have s := Trial_price_sound r.toPrefixOK u.matched
  rw [u.price.back] at s
  have k : i ∉ marksExtra t := mt erase_extra h
  have nt : i ∉ tagsFor t direct := fun l =>
    k (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,tagsFor_sub _ _ l⟩))
  have nl : ¬lost t.q i := fun l =>
    k (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,l⟩))
  simp only [labelsFee,Tree.laws,pinLaw,fees,defaultPrices,planPrice,nt,if_false,
    ordinaryPrice,nl,stencil,no_bonus (u.clean h)]
  apply (ordinary_stamp s j).trans
  have m := blockCount_pos Q.P.sample
  rw [show constantFee (priceData A bg ch a).R (priceData A bg ch a).T 0 /
      ((blockCount (priceData A bg ch a).N:ℝ)*(priceData A bg ch a).A₀) =
      (blockCount A.n:ℝ)⁻¹ * (constantFee (radius₀ bg h₀) bg.T 0 / ch.A₀) by
        change constantFee (radius₀ bg h₀) A.T 0 / ((blockCount A.n:ℝ)*ch.A₀) = _
        rw [u.matched.2.1];simp only [div_eq_mul_inv,mul_inv];ring,
    ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_inv_of_pos m,ENNReal.ofReal_natCast]
  exact mul_le_mul_right (ENNReal.ofReal_le_ofReal (le_max_right ..)) _

lemma Model.all_stamps (i : Ed t.q) : ∑ j, labelsFee Q ch a t direct i j ≤ Plain.rent ch a := by
  let W := stamp A.T Q.P.sample
  have m (j) : MeasurableSet (W j) := stamp_meas (u.matched.2.1.symm ▸ bg.hT) _ j
  have dis : Pairwise (Disjoint on W) := by
    intro j k ne
    exact Set.disjoint_left.mpr fun x h g => ne (Eq.trans (Eq.symm h) g)
  unfold labelsFee
  have J := measure_iUnion (μ:=Tree.laws (fees Q ch a t direct) i) dis m
  rw [tsum_fintype] at J
  rw [← J]
  exact (measure_mono (subset_univ _)).trans ((u.no_tax i).trans
    (ENNReal.ofReal_le_ofReal (le_max_left ..)))

lemma Model.stamps :
    photoLaw Q ch a t direct Z ≤ (Plain.rent ch a ^ Fintype.card (Ed t.q) *
      ENNReal.ofReal (Counting.prob t.q.tree (blockCount A.n) (allowanceU bg Mp ch.B))) *
      (boxFee bg h₀ C₀ * power A.n (3*dg bg err/2)) := by
  letI := u.finite
  let J := Pins.variationCap ch.B (clockBudget bg Mp)
  let F := Counting.feasible t.q.tree (blockCount A.n) J
  let U := fun a : Counting.Tags t.q.tree (blockCount A.n) =>
    (univ.pi fun e => stamp A.T Q.P.sample (a e)) ×ˢ box bg h₀ C₀ A.n
  have sub : Z ⊆ ⋃ a ∈ F, U a := by
    intro z hz
    obtain ⟨P,r⟩ := u.live _ hz
    refine Set.mem_iUnion.mpr ⟨treeBins t.q Q.P.sample (observedTimes z.1),?_⟩
    exact Set.mem_iUnion.mpr ⟨r.reg.bins,fun _ _ => rfl,r.root u.cal u.matched⟩
  refine (measure_mono sub).trans ((measure_biUnion_finset_le ..).trans ?_)
  have hm : 0 < blockCount A.n := Nat.cast_pos.mp (blockCount_pos Q.P.sample)
  have hL : 2 * J + 3 * (blocked t).card ≤ allowanceU bg Mp ch.B := by
    have w : ((blocked t).card:ℝ) ≤ 6 * (Gcut bg:ℝ) := by exact_mod_cast blocked_card t
    unfold allowanceU
    dsimp [J]
    linarith
  simp only [photoLaw,U,Measure.prod_prod,Measure.pi_pi,box_volume,←Finset.sum_mul]
  exact mul_le_mul' (spread_bound _ _ hm hL u.all_stamps u.single_stamp) le_rfl

variable (f : Quote F ch Mp C₀ a J₀)
include f
lemma Model.secondary :
    photoLaw Q ch a t direct Z ≤ (J₀ ^ Fintype.card H.verts)^2 *
      (power A.n (3*dg bg err/2) *
        ENNReal.ofReal (Counting.prob t.q.tree (blockCount A.n) (allowanceU bg Mp ch.B))) := by
  refine u.stamps.trans ((mul_le_mul' (mul_le_mul' (edges_all f t f.bin) le_rfl)
    (mul_le_mul' (fixed f t f.root) le_rfl)).trans_eq ?_)
  rw [sq]
  ac_rfl

end
end NewtonI.Seed

