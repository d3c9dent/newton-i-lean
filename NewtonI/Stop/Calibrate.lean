import NewtonI.Count.Fan
import NewtonI.Tree.Survey
import NewtonI.Bulk.Proposition

open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff Sym2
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

open NewtonI.Coordinates Physical.PinLedger Physical.SyncPin NewtonI.Tree
open Coarse.Single
attribute [local irreducible] Pins.Powers.wide Pins.Powers.fine Pins.Powers.levels Sync.size

abbrev totalError (bg : Physical.Background) (err : ℝ) :=
  Restore.chosenError bg (refineErr bg err)

lemma positive (bg : Physical.Background) (h : 0 < err) : 0 < totalError bg err :=
  Restore.chosen_pos bg (refine_pos bg h)
lemma small (bg : Physical.Background) (err : ℝ) : totalError bg err ≤ err :=
  (Restore.chosen_le bg _).trans (min_le_left _ _)

/-- Complete the deterministic facts without re-selecting B,c or the field constant. -/
lemma complete_choice (ch : FixedChoice bg err h₀) (tight : Tight bg err)
    (reserve : Restore.Reserved bg err) (Mp : ℕ) (hc : 2 ≤ C₀) (a : ℝ)
    (base : ∀ᶠ n : ℕ in atTop, EventualFacts bg err (diagTime bg Mp ch.B)
        h₀ ch.B ch.c ch.A₀ C₀ n)
    (forest : ∀ᶠ n : ℕ in atTop, ∀ {A : Cover.Family}, A.n = n → ∀ R : Trial A,
      R.rankControl (ranks bg err h₀) ch.c ch.B →
      R.smallTrees (pinLimits bg).k (dTree bg err)) :
    ∀ᶠ n : ℕ in atTop, Calibrated ch Mp C₀ a n := by
  have z : ∀ᶠ n in atTop, ∀ i ≤ Gcut bg, ∀ {A : Cover.Family}, Matches bg A n →
      ∀ P : Trial A, P.q = qChoice bg err h₀ →
        Restore.Room P bg i (trackCost bg Mp ch.B) ch.c :=
    (Filter.eventually_all_finite (Set.finite_Iic _)).mpr fun i hi =>
      Restore.room_large tight reserve hi ch (trackCost bg Mp ch.B)
  filter_upwards [base,z,pinFacts_eventual bg h₀,books_eventual bg h₀ Mp ch forest,
    l_pinmoments bg h₀,enough bg h₀ ch.hc,Trial.repeat_eventual (qChoice bg err h₀),
    Trial.trace_eventual _ bg.H bg.M bg.E ch.hFits,
    Occupation.light_eventual _ ch.hFits,slow_room bg a] with n b r g f u h t y l s
  have tim : trackCost bg Mp ch.B + 4 ≤ diagTime bg Mp ch.B := by
    unfold diagTime
    linarith only
  have ts : TimeFacts bg h₀ ch.c ch.B Mp n :=
    fun ha hm R hq => ⟨g ha hm R hq,f ha hm R hq⟩
  exact ⟨⟨⟨tight,hc,tim,b,ts,u,h,t,y⟩,reserve,r⟩,l,s,hc⟩

def armPower (c : ℝ) := 5 + 4 / c^2
lemma arm_nn (c : ℝ) : 0 ≤ armPower c := by unfold armPower; positivity

def maskPrice (bg : Physical.Background) (err C D c : ℝ) :=
  max 3 (4 * shortCost (K0 bg err) bg.H bg.M (armPower c) C D * Trial.series)

/-- The probe constants may be supplied before c. The field constant is
then computed using precisely the short-arm budget of the resulting choice. -/
theorem choose_cost (base : Physical.Background) (he : 0 < err)
    (Mp : ℕ) (hc : 2 ≤ C₀) (a C D : ℝ) :
    let η := totalError base err
    let hp := positive base he
    ∃ v : ℝ, ∃ ch : FixedChoice (base.withCost v) η hp,
      Large (K0 base η) base.H base.M (armPower ch.c) C D (C1choice (base.withCost v)) ∧
      2 ≤ ch.B ∧ TubeBudget (base.withCost v) η ∧
      ∀ᶠ n : ℕ in atTop, Calibrated ch Mp C₀ a n := by
  intro η hp
  have trees := graphs_eventual (P:=ranks base η hp)
    (dRank_lt_tree base hp) (dTree_lt_tenth base hp) (pinLimits base).k (k1 base η)
  obtain ⟨v,ch,hv,⟨hB,tr⟩,_,ev⟩ := simultaneous_selection_cost base hp
    (diagTime base Mp) (diagTime_one base Mp) hc ((eventually_ge_atTop 2).and trees)
    (maskPrice base η C D)
  let bg := base.withCost v
  refine ⟨v,ch,?_,hB,tube_budget base he,?_⟩
  · change 2 < max 3 v ∧ _ ≤ max 3 v
    exact ⟨lt_of_lt_of_le (by norm_num) (le_max_left _ _),
      (show 4 * shortCost (K0 base η) base.H base.M (armPower ch.c) C D * Trial.series ≤ v
        from (show _ ≤ maskPrice base η C D ch.c from le_max_right _ _).trans_eq hv.symm).trans (le_max_right _ _)⟩
  apply complete_choice ch (tune base (Restore.margin_pos base (refine_pos base he)))
    (Restore.take_reserve base (refine_pos base he)) Mp hc a ((eventually_ge_atTop _).mono ev)
  filter_upwards [tr ch.c ch.hc] with n f A hn R h
  exact (f hn R h).1

end
end NewtonI.Stop

