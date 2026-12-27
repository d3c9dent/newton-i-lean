import NewtonI.Singles.Paper
import NewtonI.Reduce.Grow
import NewtonI.Reduce.Seed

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
variable {e f : Edge A.n} {z : Sym2 (Fin A.n)} {i : Ed q}
  {X : Sample A.n → Trial A} {E : Set (Sample A.n)} {δ : ℝ} {σ : Arc.Parameters}


/-- The cycle list and the growth threshold are fixed before the first-rank budget. -/
def mu₁ : ℝ := 10 ^ (-12:ℤ)
def negativeAllowance (bg : Background) : ℝ := 500 * ((Gcut bg:ℝ)+1)^3 * alpha bg

lemma seedB_le_main (bg : Background) : seedB bg ≤ bCyc bg := by
  have t : seedB bg ≤ nu bg := pin_level_le bg _
  exact t.trans (by unfold nu bCyc; linarith only [lam_pos bg])

lemma mainK (bg : Background) : kCyc bg ≤ seedK bg := seedK_ge bg (seedB_le_main bg)

lemma small_alpha (bg : Background) :
    alpha bg < 1/10^7*((Gcut bg:ℝ)+1)^(-4:ℤ) := by
  have l := alpha_lt_cap bg
  have k : alpha bg < 1/(10^7*((Gcut bg:ℝ)+1)^4) :=
    l.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_right _ _))))
  simpa only [zpow_neg,zpow_ofNat,div_eq_mul_inv,mul_inv,mul_assoc] using k

lemma alpha_gap (bg : Background) :
    10^8 * ((Gcut bg:ℝ)+1)^4 * alpha bg < (testParams bg).a := by
  rw [test_a,mul_comm]
  exact (lt_div_iff₀ (by positivity)).mp (alpha_seed bg)

lemma neg_gap (bg : Background) : negativeAllowance bg < (testParams bg).a / 10^4 := by
  have p : 1 ≤ (Gcut bg:ℝ)+1 := le_add_of_nonneg_left (by positivity)
  have l := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ p (show 3 ≤ 4 by decide)) (alpha_pos bg).le
  unfold negativeAllowance
  linarith only [l,alpha_gap bg,(testParams bg).a_pos]

lemma star_gap (bg : Background) :
    10^6*((Gcut bg:ℝ)+1)^2 * max (zeta bg) (lamStar bg) < min mu₁ alpha0 := by
  have g := (lt_div_iff₀ (by positivity)).mp (lam_seed bg)
  rw [max_eq_right (by unfold zeta lamStar; linarith only [lam_pos bg])]
  unfold lamStar mu₁
  linarith only [g]

lemma nu_gap (bg : Background) : nuPin bg < alpha bg / 10^4 := by
  have t : nuPin bg ≤ alpha bg / 20000 := min_le_right _ _
  linarith only [t,alpha_pos bg]

lemma time_gaps (bg : Background) (he : 0 < err) :
    seedTau bg < 10^(-5:ℤ) * seedB bg ∧ seedEta bg < seedTau bg / 100 ∧
    Physical.eps bg err < seedEta bg / 100 ∧ gamma bg err < seedEta bg / 100 ∧
    d2 bg < seedEta bg / 100 := by
  have t := seedTau_pos bg
  have j := seedEta_pos bg
  have d : d2 bg ≤ seedEta bg / 1000 := min_le_left _ _
  refine ⟨?_,?_,?_,?_,?_⟩
  · unfold seedTau;norm_num;linarith only [seedB_pos bg]
  · unfold seedEta;linarith only [t]
  all_goals linarith only [d,j,eps_seed bg he,four_gamma bg he]


end
end NewtonI.Seed
