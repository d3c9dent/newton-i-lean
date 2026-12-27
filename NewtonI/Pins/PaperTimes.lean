import NewtonI.Pins.PlanSelect
import NewtonI.Pins.Matched

/-! Newton-I, Lemma goodtimes. All choices (including the joint elapsed
time budget) are fixed before the common threshold. -/
open SimpleGraph MeasureTheory Set Filter Function
open scoped ENNReal Topology Classical Sym2
open CoulombR3.Section1
namespace NewtonI.Physical
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 5500
open Trial Pair Weights Particles Prefix Passage CoulombR3.Section2 Timing
open CoulombR3.Section3 CoulombR3.Section3.Pins
open CoulombR3.Section2.Reduction CoulombR3.Section2.Reduction.Blocks
open CoulombR3.Section2.Sync NewtonI.Forest
namespace PinLedger
variable {A : Cover.Family} {H : (Complete A.n).Subgraph} {R : Trial A}
  {bg : Background} {Mp : ℕ} {err c B : ℝ} {herr : 0 < err}
  {D : (Complete A.n).Subgraph} {a s : ℕ → ℝ}

def TimeFacts (bg : Background) {err : ℝ} (herr : 0 < err)
    (c B : ℝ) (Mp n : ℕ) : Prop :=
  ∀ {A : Cover.Family}, A.n = n → Matches bg A n →
  ∀ R : Trial A, R.q = qChoice bg err herr →
    (R.Stopped → ∀ i ≤ (Gcut bg), R.PinFacts bg i) ∧
    (R.rankControl (ranks bg err herr) c B → AdmitsBook R bg herr c B Mp)

theorem select_books (bg : Background) {err CdaggerD : ℝ}
    (herr : 0 < err) (Mp : ℕ) (hCd : 2 ≤ CdaggerD)
    {extra : ℝ → Prop} (ev : ∀ᶠ B in atTop, extra B) :
    ∃ ch : FixedChoice bg err herr,
      extra ch.B ∧ 1 ≤ diagTime bg Mp ch.B ∧
      trackCost bg Mp ch.B + 4 ≤ diagTime bg Mp ch.B ∧
      ∀ n ≥ ch.N0,
        EventualFacts bg err (diagTime bg Mp ch.B) herr ch.B ch.c ch.A₀ CdaggerD n ∧
        TimeFacts bg herr ch.c ch.B Mp n := by
  have t := graphs_eventual (P := ranks bg err herr)
    (dRank_lt_tree bg herr) (dTree_lt_tenth bg herr) (pinLimits bg).k (k1 bg err)
  obtain ⟨ch,⟨e,tree⟩,o,evf⟩ := simultaneous_selection_with bg herr
    (diagTime bg Mp) (diagTime_one bg Mp) hCd (ev.and t)
  have ht : ∀ᶠ n : ℕ in atTop, ∀ {A : Cover.Family}, A.n = n → ∀ R : Trial A,
      R.rankControl (ranks bg err herr) ch.c ch.B →
      R.smallTrees (pinLimits bg).k (dTree bg err) := by
    filter_upwards [tree ch.c ch.hc] with n h A ha R hr
    exact (h ha R hr).1
  have ht' : ∀ᶠ n : ℕ in atTop, ch.N0 ≤ n ∧ TimeFacts bg herr ch.c ch.B Mp n := by
    filter_upwards [eventually_ge_atTop ch.N0, pinFacts_eventual bg herr,
      books_eventual bg herr Mp ch ht] with n hn p b
    exact ⟨hn,fun ha hm R hq => ⟨p ha hm R hq, b ha hm R hq⟩⟩
  obtain ⟨N0,hN⟩ := eventually_atTop.1 ht'
  refine ⟨{ ch with N0 := N0 },e,o,?_,fun n hn =>
    ⟨evf n (hN n hn).1, (hN n hn).2⟩⟩
  change trackCost bg Mp ch.B + 4 ≤ trackCost bg Mp ch.B + 6
  linarith only

theorem l_goodtimes_list (bg : Background) {err CdaggerD : ℝ}
    (herr : 0 < err) (Mp : ℕ) (hCd : 2 ≤ CdaggerD) :
    let η := pinErr bg err
    let he := pinErr_pos bg herr
    ∃ ch : FixedChoice bg η he,
      1 ≤ diagTime bg Mp ch.B ∧ trackCost bg Mp ch.B + 4 ≤ diagTime bg Mp ch.B ∧
      ∀ n ≥ ch.N0,
        EventualFacts bg η (diagTime bg Mp ch.B) he ch.B ch.c ch.A₀ CdaggerD n ∧
        TimeFacts bg he ch.c ch.B Mp n := by
  obtain ⟨ch,_,h⟩ := select_books bg (pinErr_pos bg herr) Mp hCd
    (Eventually.of_forall (fun _ => True.intro))
  exact ⟨ch,h⟩

lemma pin_tracks {E Q : PairId A.n → Set ℝ} {t : PairId A.n → ℝ}
    (ht : t ∈ admissible H A.T R.P.sample B (clockBudget bg Mp) E Q) :
    stampVariation (restamp H (bins (Fin A.n) A.T R.P.sample) t) ≤
        variationCap B (clockBudget bg Mp) ∧
      Tracks H A.T t (baseTrack bg Mp B) := ht.2

end PinLedger
end
end NewtonI.Physical
