import NewtonI.Singles.Table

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
variable (w : Venue X E ch Mp C₀ C a) (c₀ : Coins bg err a A.n)

def ledger (X : Sample A.n → Trial A) (E : Set (Sample A.n)) (ch : FixedChoice bg err h₀)
    (Mp g : ℕ) (u : Levels A.n) (t : Tickets (scaleRange bg h₀) g A.n) :=
  ∑ d : Badge A t.2, ∑ h : Ed t.2.q, total X E ch Mp t.2 d h u

include w f c₀

lemma invoices (t : Entry bg h₀ g H) (d : Badge A t) (h : Ed t.q) (u : Levels A.n) :
    total X E ch Mp t d h u ≤ premium bg err u g *
      debit A ch Mp C₀ a (2*lam bg) t (marginal ch Mp J t u) ∧
    (Fintype.card H.verts ≤ 101*blockCount A.n ∨ total X E ch Mp t d h u ≤ 0) := by
  have band : Restore.Band bg (2*lam bg) :=
    ⟨by linarith only [Restore.bPlus_small bg,lam_pos bg],le_rfl⟩
  rcases develop w band t d h u with z|⟨Q,Z,v,z⟩
  · exact ⟨z.trans bot_le,.inr z⟩
  exact ⟨z.trans (mul_le_mul' le_rfl (debit_mono t (v.spend f w.allow c₀ w.scale))),.inl v.size⟩

lemma valid (g : ℕ) (u : Levels A.n) :
    ValidCost (principal J).toReal (goal bg err) 2 (allowanceU bg Mp ch.B + 3)
      (blockCount A.n) (ledger X E ch Mp g u) := by
  rintro ⟨H,t⟩
  unfold ledger
  by_cases s : Fintype.card H.verts ≤ 101 * blockCount A.n
  · have band : Restore.Band bg (2*lam bg) :=
      ⟨by linarith only [Restore.bPlus_small bg,lam_pos bg],le_rfl⟩
    have v := table f w.allow w.matched w.scale c₀ t band u s
    rw [←Finset.card_univ,←nsmul_eq_mul,←Finset.sum_const,←Finset.card_univ,←nsmul_eq_mul,
      ←Finset.sum_const] at v
    exact (Finset.sum_le_sum fun d _ => Finset.sum_le_sum fun h _ => (invoices f w c₀ t d h u).1).trans v
  calc
    _ ≤ ∑ _d : Badge A t, ∑ _h : Ed t.q, (0:ℝ≥0∞) := Finset.sum_le_sum fun d _ =>
      Finset.sum_le_sum fun h _ => (invoices f w c₀ t d h u).2.resolve_left s
    _ ≤ _ := by simp

end
end NewtonI.Singles
