import NewtonI.Singles.Integrate
import NewtonI.Singles.Count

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

/-- Section 8.3. One uniform exponent suffices since the passage depth is the
smaller of the two margins. The prices and threshold precede the two histories
of the comparison argument and the choice of a triggering edge. -/
theorem p_singles (F : NewtonBackground) (ch : FixedChoice bg err h₀) (Mp : ℕ) (C₀ a : ℝ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ᶠ n : ℕ in atTop,
      ∀ {A : Cover.Family}, A.n = n → A.D.B = F →
        ∀ (X : Sample A.n → Trial A) E C, Venue X E ch Mp C₀ C a →
          priorLaw A (E ∩ event X ch) ≤ ENNReal.ofReal (L * (n:ℝ)^(-(df bg err/2))) := by
  obtain ⟨J,f⟩ := quote F ch Mp C₀ a
  have p := df_pos bg h₀
  obtain ⟨L,h,v⟩ := ticket_sum (scaleRange bg h₀) (principal_finite f).1 (goal bg err) 2
    (allowanceU bg Mp ch.B + 3) (show 0 < df bg err/8 by positivity)
  refine ⟨20 * Gcut bg * L,by positivity,?_⟩
  filter_upwards [coins bg h₀ a, exp_small ch, count_cost p] with n z s count
  intro A e k X E C w
  subst n F
  rw [inter_comm,← Measure.restrict_apply' w.meas]
  have r (u : Levels A.n) (g : ℕ) :
      ∑ t, ledger X E ch Mp g u t ≤ ENNReal.ofReal (L * (A.n:ℝ)^(goal bg err + df bg err/8)) :=
    v A.n (blockCount A.n) g (Nat.cast_pos.mp (zero_lt_one.trans_le z.ge))
      (one_le_blockCount w.allow.ge) _ (valid f w z g u)
  refine (markov w s).trans (le_trans (ENNReal.div_le_div_right
    (Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun g _ => r u g) _) ?_)
  simp only [Finset.sum_const,Finset.card_range,Finset.card_univ,nsmul_eq_mul]
  exact total_cost h.le z.ge count _

end
end NewtonI.Singles
