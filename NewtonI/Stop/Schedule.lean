import NewtonI.Stop.First

open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal Sym2
namespace NewtonI.Stop
open CoulombR3.Section1 CoulombR3.Section2 SimpleGraph CoulombR3.Section3
open NewtonI.Particles Physical Physical.Trial Timing
noncomputable section
set_option maxHeartbeats 1650000
set_option synthInstance.maxHeartbeats 110000
set_option maxRecDepth 5000
set_option synthInstance.maxSize 8192
variable {A : Cover.Family} {P Q : Trial A} {bg : Physical.Background}
  {err C₀ a C D G c B : ℝ} {h₀ : 0 < err} {ch : FixedChoice bg err h₀}
  {n k Mp : ℕ} {i j : Fin A.n} {e f : Edge A.n} {s t u : ℝ}

open Pair Weights Passage FirstEquality
variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] {R : X → Trial A}
  {q : Settings} {α₀ : Arc.Parameters} {τ : X → ℝ}

open NewtonI.Coordinates Descent
attribute [local irreducible] Pins.Powers.wide Pins.Powers.fine Pins.Powers.levels Sync.size
variable {F : NewtonBackground}

def clocks (ch : FixedChoice bg err h₀) (ha : 0 < a) : Arc.Parameters :=
  ⟨a,ch.A₀,ha,ch.hA,ch.hA1⟩

/-- One set of parameters controls the bulk, stopping time, graph
and aggregate estimates. The backwards window is fixed before n. -/
structure Timed (F : NewtonBackground) (ch : FixedChoice bg err h₀)
    (Mp : ℕ) (C₀ a C D : ℝ) (n : ℕ) : Prop extends Prices F ch Mp C₀ a C D n where
  pos : 0 < a
  ready : (qChoice bg err h₀).Ready bg.T bg.H bg.M bg.L0 (clocks ch pos) bg.p bg.pTube n
  weights : Trial.WeightSize (qChoice bg err h₀) bg.H bg.M n
  gap : C₀ < (n:ℝ)^(df bg err-dg bg err)
  endRank : ∀ {A : Cover.Family}, A.n = n → ∀ P : Trial A,
    P.rankControl (ranks bg err h₀) ch.c ch.B → P.Terminal (ranks bg err h₀) ch.c ch.B
  start : Start.iid F (Fin n) (Start.Admitted F bg err ch.A₀ n)ᶜ ≤ Start.fee F bg err ch.A₀ n
  total : ∀ {A : Cover.Family}, A.n = n → Matches bg A n →
    Start.iid F (Fin A.n) (Descent.atLimit A ch C₀) ≤ 2 * ENNReal.ofReal ((n:ℝ)^(-dg bg err/4))
  slowest : ∀ {A : Cover.Family}, A.n = n → Matches bg A n →
    Start.iid F (Fin A.n) (FastMass A bg h₀) ≤
      ENNReal.ofReal (Early.earlyC F bg * Real.log n * (n:ℝ)^(-df bg err))

lemma timed (p : ∀ᶠ n in atTop, Prices F ch Mp C₀ a C D n) (ha : 0 < a)
    (hc : Descent.threshold F bg (dg bg err) ≤ C₀) :
    ∀ᶠ n in atTop, Timed F ch Mp C₀ a C D n := by
  obtain ⟨_,s⟩ := p.exists
  have gg : 0 < df bg err-dg bg err := by linarith [dg_df bg h₀,dg_pos bg h₀]
  have ds : 0 ≤ Descent.span (dg bg err) := by unfold Descent.span; linarith [dg_pos bg h₀]
  filter_upwards [p, (qChoice bg err h₀).ready bg.T bg.H bg.M bg.L0 (clocks ch ha) bg.hT ch.hFits,
    Trial.weight_eventual _ bg.H bg.M ch.hFits,
    ((tendsto_rpow_atTop gg).comp tendsto_natCast_atTop_atTop).eventually (eventually_gt_atTop C₀),
    terminal_eventual ch s.bigB,Start.start_large F bg h₀ ch.hA,
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop (1:ℝ)),sparse_window bg ds,Early.l_earlydepth F bg h₀]
    with n r o w g t l u d k
  refine ⟨r,ha,o,w,g,t,l,?_,fun {A} => k A⟩
  intro A j m
  subst n
  exact aggregate_bound F r.nodes.toTuned m u d hc

theorem common_prices (F : NewtonBackground) (base : Physical.Background)
    (he : 0 < err) (Mp : ℕ) (ha : 0 < a) :
    let η := totalError base err
    let hp := positive base he
    let C₀ := Descent.threshold F base (dg base η)
    ∃ C D v : ℝ, ∃ ch : FixedChoice (base.withCost v) η hp,
      ∀ᶠ n : ℕ in atTop, Timed F ch Mp C₀ a C D n := by
  intro η hp C₀
  obtain ⟨C,D,v,ch,p⟩ := setup F base he Mp (threshold_le F base (dg base η)) a
  exact ⟨C,D,v,ch,timed p ha le_rfl⟩

end
end NewtonI.Stop
