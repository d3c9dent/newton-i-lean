import NewtonI.Seed.Menu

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

variable {ι : Type} [Fintype ι] {m₀ : Menu A bg h₀ k} {owner : Owners A.n bg h₀ k ι}
  {b : ℝ≥0∞} {o₁ : ι} {j₁ : Fin k} {pr : (X y).Prescribed Mp}

lemma Grown.payment (g : Grown P bg I J) (s : Stop.Usable P ch C₀ C)
    (tune : Tuned bg ch Mp C₀ A.n) (m : Matches bg A A.n) (sb : StampBudget ch A.n)
    (L : PinLedger.Book A.n) (p : Full A.n → P.Prescribed Mp)
    (ok : ∀ H ∈ retained P ch J, (L H).Valid bg P)
    (pr : ∀ H ∈ retained P ch J, P.CompatibleIQ (p H) ((L H).iq P)) :
    1 ≤ ∑ H ∈ retained P ch J,
      amount P bg err J H * (Pins.timeProduct P.eventμ H).real (timesOf P bg ch.B (L H) (p H)) := by
  have a := s.toPrefixOK
  have u := ((tune.times rfl m P s.choice).2 s.rankOK s.stop
    (a.word a tune m).tl s.groups J _ _ (g.cases ch)).2 L ok
  have h := (u p pr).1
  refine (g.normalized sb).trans ((mul_le_mul_of_nonneg_left h (factor_pos ..).le).trans_eq ?_)
  unfold timeCost
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun _ _ => (mul_assoc _ _ _).symm)

lemma Grown.load (g : Grown P bg I J) (s : Stop.Usable P ch C₀ C)
    (tune : Tuned bg ch Mp C₀ A.n) (m : Matches bg A A.n) (sb : StampBudget ch A.n)
    (L : PinLedger.Book A.n) (p : Full A.n → P.Prescribed Mp)
    (ok : ∀ H ∈ retained P ch J, (L H).Valid bg P)
    (pr : ∀ H ∈ retained P ch J, P.CompatibleIQ (p H) ((L H).iq P)) (b : ℝ≥0∞) :
    min b 1 ≤ ∑ H ∈ retained P ch J,
      loadCost P bg err J H (timesOf P bg ch.B (L H) (p H)) b := by
  have a := ENNReal.ofReal_le_ofReal (g.payment s tune m sb L p ok pr)
  rw [ENNReal.ofReal_one,ENNReal.ofReal_sum_of_nonneg
    (fun H _ => mul_nonneg (amount_pos ..).le measureReal_nonneg)] at a
  refine (le_mul_of_one_le_left' a).trans ?_
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro H _
  rw [loadCost,ENNReal.ofReal_mul (amount_pos ..).le,mul_right_comm]
  exact mul_le_mul_right ENNReal.ofReal_toReal_le _

def Covered (M : Menu A bg h₀ k) (P : Trial A) (ch : FixedChoice bg err h₀)
    (Mp : ℕ) (y : Sample A.n) (ass : Owners A.n bg h₀ k ι) (o : ι) (b : ℝ≥0∞) :=
  ∃ I J, Grown P bg I J ∧
    ∀ H ∈ retained P ch J, Requests M P ch Mp y ass o J H b

variable (b₀ : Stop.Known X (qChoice bg err h₀) σ)
include b₀

lemma collect (w : Population X E ch Mp C₀ C a) (hy : y ∈ E) (sb : StampBudget ch A.n)
    (c : Covered m₀ (X y) ch Mp y owner o₁ b) :
    min b 1 ≤ ∑ H, assigned b₀ E ch Mp m₀ y owner o₁ H := by
  obtain ⟨I,J,g,c⟩ := c
  have s := w.prior _ hy
  have z (H : Full A.n) :
      ∃ (p : PinLedger.Plan H) (pr : (X y).Prescribed Mp), H ∈ retained (X y) ch J →
        p.Valid bg (X y) ∧ (X y).CompatibleIQ pr (p.iq (X y)) ∧
        loadCost (X y) bg err J H (timesOf (X y) bg ch.B p pr) b ≤
          assigned b₀ E ch Mp m₀ y owner o₁ H := by
    by_cases h : H ∈ retained (X y) ch J
    · obtain ⟨p,pr,z⟩ := offer b₀ s hy g h (c H h)
      exact ⟨p,pr,fun _ => z⟩
    exact ⟨⟨0,⊥,[],id,∅⟩,emptyList (X y) Mp,fun a => (h a).elim⟩
  choose L p r using z
  refine (g.load s w.tuned w.matched sb L p (fun H h => (r H h).1)
    (fun H h => (r H h).2.1) b).trans ?_
  exact (Finset.sum_le_sum (fun H h => (r H h).2.2)).trans
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => bot_le))

lemma pooled (w : Population X E ch Mp C₀ C a) (hy : y ∈ E) (sb : StampBudget ch A.n)
    (ass : Owners A.n bg h₀ k ι) (fee : ι → ℝ≥0∞) (pay : 1 ≤ ∑ i, min (fee i) 1)
    (valid : ∀ i, fee i ≠ 0 → Covered m₀ (X y) ch Mp y ass i (fee i)) :
    1 ≤ total b₀ E ch Mp m₀ y := by
  refine pay.trans ((Finset.sum_le_sum ?_).trans (total_assigned b₀ E ch Mp m₀ y ass))
  intro i _
  by_cases e : fee i = 0
  · simp [e]
  exact collect b₀ w hy sb (valid _ e)

end
end NewtonI.Seed
