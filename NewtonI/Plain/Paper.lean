import NewtonI.Plain.Markov

open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal Sym2
namespace NewtonI.Plain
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

open scoped NewtonI.Descent
variable {t : Entry bg h₀ g H} {d : Badge A t} {D₀ : Full A.n} {f₀ : ℕ → ℝ}
variable {X : Sample A.n → Trial A} {E : Set (Sample A.n)} {δ : ℝ}
open Coarse
variable {J : ℝ≥0∞}

/-- Newton-I, Proposition p:plain.  The constant is fixed before n, the stopping
map and the measurable subevent of admissible initial samples. -/
theorem p_plain (F : NewtonBackground) (ch : FixedChoice bg err h₀) (Mp : ℕ) (C₀ a : ℝ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ᶠ n : ℕ in atTop,
      ∀ {A : Cover.Family}, A.n = n → A.D.B = F →
        ∀ (X : Sample A.n → Trial A) E C, Venue X E ch Mp C₀ C a →
          priorLaw A (E ∩ crossing X ch) ≤ ENNReal.ofReal (L * (n:ℝ)^(-slope bg err)) := by
  let I := Finset.range (5*Kstar bg)
  choose! L y z using fun g (h : g ∈ (I : Set ℕ)) =>
    rank_estimate F ch Mp C₀ a (Finset.mem_range.mp h)
  refine ⟨∑ g ∈ I, L g,Finset.sum_nonneg (fun i h => (y i h).le),?_⟩
  filter_upwards [bounded_ranks ch] with n t
  intro A h m X E C w
  subst n
  rw [Finset.sum_mul, ENNReal.ofReal_sum_of_nonneg (fun i j =>
    mul_nonneg (y i j).le (Real.rpow_nonneg (Nat.cast_nonneg _) _)),
    inter_comm, ← Measure.restrict_apply' w.meas]
  refine (measure_mono_ae ?_).trans ((measure_biUnion_finset_le I (hit X ch)).trans ?_)
  · filter_upwards [ae_restrict_mem w.meas] with x hx
    intro k
    obtain ⟨g,v,o⟩ := t rfl (X x) (w.prior x hx).rankOK k
    exact Set.mem_iUnion.mpr ⟨g,Set.mem_iUnion.mpr ⟨Finset.mem_range.mpr v,o⟩⟩
  exact Finset.sum_le_sum fun i j => z i j m X E C w

lemma strict_rank (P : Trial A) :
    ¬P.rankClear (ranks bg err h₀) ch.c ch.B ↔
      ∃ g ≤ (ranks bg err h₀).r, P.N^rankThreshold (Kstar bg) (dRank bg err) g ≤
        P.rankZ (ranks bg err h₀) ch.c ch.B g := by
  unfold rankClear
  push Not
  rfl

end
end NewtonI.Plain
