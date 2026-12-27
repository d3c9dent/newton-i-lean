import NewtonI.Singles.Invoices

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

def pile (P : Trial A) (ch : FixedChoice bg err h₀) (Mp g : ℕ)
    (u : Levels A.n) (t : Tickets (scaleRange bg h₀) g A.n) :=
  byTicket P ch Mp u t.2

lemma regroup (P : Trial A) (ch : FixedChoice bg err h₀) (Mp : ℕ) (u : Levels A.n) :
    pooled P ch Mp u = ∑ g ∈ Finset.range (Gcut bg), ∑ t, pile P ch Mp g u t := by
  unfold pooled allGrades
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [Fintype.sum_sigma]
  rfl

include w
lemma meas_pile (u : Levels A.n) (t : Tickets (scaleRange bg h₀) g A.n) :
    Measurable (fun y => pile (X y) ch Mp g u t) := by
  obtain ⟨_,r⟩ := w.read
  exact Finset.measurable_sum _ fun d _ =>
    Finset.measurable_sum _ fun h _ => dueB r ch Mp t.2 d h u

lemma int_pile (u : Levels A.n) (t : Tickets (scaleRange bg h₀) g A.n) :
    (∫⁻ y in E, pile (X y) ch Mp g u t ∂priorLaw A) = ledger X E ch Mp g u t := by
  obtain ⟨_,r⟩ := w.read
  unfold pile byTicket ledger
  rw [lintegral_finsetSum _ (fun d _ => Finset.measurable_sum _ fun h _ =>
    dueB r ch Mp t.2 d h u)]
  exact Finset.sum_congr rfl fun d _ => lintegral_finsetSum _ (fun h _ => dueB r ch Mp t.2 d h u)

def event (X : Sample A.n → Trial A) (ch : FixedChoice bg err h₀) :=
  {y | Run.Singles (X y) ch}

lemma markov (small : Real.exp (1/(ch.c^2 * Real.log A.n)) ≤ 2) :
    (priorLaw A).restrict E (event X ch) ≤
      (∑ u, ∑ g ∈ Finset.range (Gcut bg), ∑ t, ledger X E ch Mp g u t) / ENNReal.ofReal (1/4) := by
  have m (u : Levels A.n) (g : ℕ) : Measurable (fun y => ∑ t, pile (X y) ch Mp g u t) :=
    Finset.measurable_sum _ fun t _ => meas_pile w u t
  have k (u : Levels A.n) : Measurable (fun y =>
      ∑ g ∈ Finset.range (Gcut bg), ∑ t, pile (X y) ch Mp g u t) :=
    Finset.measurable_sum _ fun g _ => m u g
  have r : Measurable (fun y => ∑ u, ∑ g ∈ Finset.range (Gcut bg), ∑ t, pile (X y) ch Mp g u t) :=
    Finset.measurable_sum _ fun u _ => k u
  refine (measure_mono_ae ?_).trans
    ((meas_ge_le_lintegral_div r.aemeasurable
      (ENNReal.ofReal_pos.mpr (by norm_num : (0:ℝ) < 1/4)).ne'
        ENNReal.ofReal_ne_top).trans (ENNReal.div_le_div_right ?_ _))
  · filter_upwards [ae_restrict_mem w.meas] with y hy
    intro v
    obtain ⟨e,u,h⟩ := hit_of_singles (w.prior y hy).toPrefixOK v
    have a := retain (w.prior y hy) w.tuned w.matched h small
    rw [regroup] at a
    exact a.trans (one_term (fun i => ∑ g ∈ Finset.range (Gcut bg), ∑ t, pile (X y) ch Mp g i t) u)
  rw [lintegral_finsetSum _ fun u _ => k u]
  refine le_of_eq (Finset.sum_congr rfl fun u _ => ?_)
  rw [lintegral_finsetSum _ fun g _ => m u g]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [lintegral_finsetSum _ fun t _ => meas_pile w u t]
  exact Finset.sum_congr rfl fun t _ => int_pile w u t

end
end NewtonI.Singles

