import NewtonI.Run.Draw

open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal Sym2
namespace NewtonI.Run
open CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section3
open NewtonI.Particles Physical Physical.Trial VP VP.Picard
noncomputable section
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 110000
set_option maxRecDepth 5500
set_option synthInstance.maxSize 8192
open scoped NewtonI.Descent
open NewtonI.Coordinates Physical.PinLedger Physical.SyncPin
open NewtonI.Tree
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine Sync.size
variable {A : Cover.Family} {P Q : Trial A} {bg : Physical.Background}
  {err C₀ a C D G c B T b κ : ℝ} {h₀ : 0 < err} {ch : FixedChoice bg err h₀}
  {n k Mp g : ℕ} {I : Initial} {ht : 0 < T} {hT : T ≤ I.T₀}

open CoulombR3.Section3.Stop (Decay)

def noRankCost (I : Initial) (ht : 0 < T) (hT : T ≤ I.T₀)
    (ch : FixedChoice bg err h₀) (L : ℝ) (n : ℕ) :=
  openCost ch (I.ref ht hT) (I.firstCost ht hT) n +
  ENNReal.ofReal (L * (n:ℝ)^(-Plain.slope bg err)) +
  2 * ENNReal.ofReal ((n:ℝ)^(-dg bg err/4)) +
  ENNReal.ofReal (Early.earlyC (I.ref ht hT) bg * Real.log n * (n:ℝ)^(-df bg err))

theorem noRank_decay (I : Initial) (ht : 0 < T) (hT : T ≤ I.T₀)
    (ch : FixedChoice bg err h₀) (L : ℝ) :
    Decay (noRankCost I ht hT ch L) := by
  have h := Decay.unit (by have := dg_pos bg h₀; positivity : 0 < dg bg err / 4)
  have u := h.add h
  simp only [← two_mul] at u
  have a := open_decay ch (I.ref ht hT) (I.firstCost ht hT)
  have b := powerCost L (Plain.slope_pos bg h₀)
  have c := logCost (Early.earlyC (I.ref ht hT) bg) (df_pos bg h₀)
  unfold noRankCost
  simp only [neg_div]
  exact ((a.add b).add u).add c

def Singles (P : Trial A) (ch : FixedChoice bg err h₀) :=
  ¬ P.starClear (ranks bg err h₀) ch.c ch.B (alpha bg) (xi bg err) ∨ Stop.Mid P

def Other (P : Trial A) (bg : Physical.Background) :=
  ¬ P.localClear ∨ (∃ i ≤ Gcut bg, ∃ e, Stop.IntervalHit P (pinParam bg i) e) ∨
    Stop.CycleHit P (kCyc bg) (aCyc bg) (bCyc bg) ∨ ¬ Stop.NoPin P bg

namespace Draw
variable (d : Draw I ht hT ch Mp C₀ C D n)

def noise := d.Eᶜ ∪ (d.E ∩ Plain.crossing d.X ch) ∪ Descent.atLimit d.A ch C₀ ∪
    Stop.FastMass d.A bg h₀

theorem law : Plain.priorLaw d.A = I.iid d.A.n := by
  change Start.iid d.A.D.B _ = _
  rw [d.field]
  exact law_id I ht hT _

theorem outside (x : Sample d.A.n) (h : x ∉ d.noise) :
    x ∈ d.E ∧ (d.X x).rankClear (ranks bg err h₀) ch.c ch.B ∧
      (Stop.Safe (d.X x) ch C₀ ∧ (d.X x).P.s = d.A.T ∨ Singles (d.X x) ch ∨ Other (d.X x) bg) := by
  simp only [noise,mem_union,mem_compl_iff,not_or,not_not] at h
  have z := h.1.1.1
  have r : (d.X x).rankClear (ranks bg err h₀) ch.c ch.B := by
    by_contra f
    exact h.1.1.2 ⟨z,f⟩
  refine ⟨z,r,?_⟩
  rcases d.chart.result x z with t|t|t|t|t
  · exact .inl t
  · right
    by_contra! f
    simp only [Singles,Other,not_or,not_not] at f
    exact t ⟨f.2.1,fun i a e y => f.2.2.1 ⟨i,a,e,y⟩,f.2.2.2.1,f.2.2.2.2,r,f.1.1⟩
  · exact .inr (.inl (.inr t))
  · exact (h.1.2 t).elim
  · exact (h.2 t).elim

theorem payment (L : ℝ)
    (p : Plain.priorLaw d.A (d.E ∩ Plain.crossing d.X ch) ≤
      ENNReal.ofReal (L * (n:ℝ)^(-Plain.slope bg err))) :
    I.iid d.A.n d.noise ≤ noRankCost I ht hT ch L n := by
  have k := d.price.total rfl d.chart.matched
  have w := d.price.slowest rfl d.chart.matched
  rw [law_id I ht hT] at k w
  rw [d.law] at p
  conv_rhs at p => rw [←d.size]
  conv_rhs => rw [←d.size]
  exact (measure_union_le ..).trans (add_le_add ((measure_union_le ..).trans
    (add_le_add ((measure_union_le ..).trans (add_le_add d.cost p)) k)) w)

end Draw

end
end NewtonI.Run
