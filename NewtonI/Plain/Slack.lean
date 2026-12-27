import NewtonI.Plain.Rent
import NewtonI.Single.Rates
import CoulombR3.Section3.PlainFront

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


open Coarse

lemma dg_rank (bg : Background) (he : 0 < err) : 6*dg bg err ≤ dRank bg err / 4 := by
  have lag := kappa_lag bg he
  have h := kappa_cf bg he
  have a := kappa_pos bg he
  have b := eps_chi bg he
  have v := lam_pos bg
  have hl : 4*kappa bg err < aCyc bg := by
    unfold Settings.power at lag
    push_cast at lag
    nlinarith only [lag,a,mul_nonneg a.le (Nat.cast_nonneg (α:=ℝ) bg.p)]
  unfold cf at h
  unfold chiMin nu at b
  have g : 4*kappa bg err ≤ dTreeCap bg err := by
    unfold dTreeCap deltaStar
    refine le_min hl.le (le_min ?_ (le_min ?_ (le_min ?_ ?_)))
    all_goals linarith only [a,h,b,v,hl,eps_err bg he]
  have t : df bg err * 20 ≤ kappa bg err := by
    have e : 10 ≤ Cf := le_max_right ..
    have l : df bg err * (2*Cf) = kappa bg err :=
      div_mul_cancel₀ _ (by have := Cf_pos; positivity)
    nlinarith only [l,e,df_pos bg he]
  unfold dRank dTree
  linarith only [g,t,dg_df bg he,a]

lemma rank_le_lam (bg : Background) (he : 0 < err) : dRank bg err ≤ lam bg := by
  have b := eps_chi bg he
  unfold chiMin nu at b
  unfold dRank
  linarith only [lam_pos bg,b,dTree_eps bg he]

lemma lam_ranks (bg : Background) :
    lam bg * (Gcut bg:ℝ) ≤ d0/6800 ∧ lam bg ≤ d0/6800 := by
  have h := lam_coarse bg
  unfold zeta at h
  have u : 1 ≤ (Gcut bg:ℝ) := by exact_mod_cast Nat.succ_le_of_lt (Nat.cast_pos.mp (Gcut_pos bg))
  have a := le_mul_of_one_le_right (lam_pos bg).le u
  constructor <;> linarith only [h,a]

lemma cover_slack (bg : Background) (he : 0 < err) (tube : Single.TubeBudget bg err) :
    kappa bg err * (60 * (bg.pTube:ℝ) + 6) ≤ lam bg / 2 := by
  have h := d2_le_chi_div_200 bg
  unfold Single.TubeBudget at tube
  unfold chiMin nu at h
  have x := kappa_cf bg he
  unfold cf at x
  have v := eps_chi bg he
  unfold chiMin nu at v
  linarith only [tube,h,x,v,lam_pos bg]

lemma boost_slack (bg : Background) (he : 0 < err) :
    kappa bg err * (1 + 2 * (bg.p:ℝ)) ≤ lam bg / 4 := by
  have h := kappa_chi bg he
  unfold chiMin nu Settings.power at h
  push_cast at h
  have p := kappa_pos bg he
  nlinarith only [h,lam_pos bg,p,mul_nonneg p.le (Nat.cast_nonneg (α:=ℝ) bg.p)]

end
end NewtonI.Plain

