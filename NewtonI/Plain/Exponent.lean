import NewtonI.Plain.Save
import NewtonI.Plain.Front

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

variable {t : Entry bg h₀ g H} {d : Badge A t} {D₀ : Full A.n} {f₀ : ℕ → ℝ}
variable {δ : ℝ} {Z : Set (TreeVolume.Config (Ed t.q))} {z : TreeVolume.Config (Ed t.q)}
open Coarse
open FirstEquality (power)
variable {F : NewtonBackground} {J : ℝ≥0∞}

lemma winning (t : Entry bg h₀ g H) :
    baseExp t + (3*dg bg err/2 + gain bg g) ≤ win bg err g ∧
      baseExp t + 3*dg bg err/2 ≤ 2 := by
  have s := high_exp t
  have p : 0 ≤ 13*nu bg*(Gcut bg:ℝ) :=
    by have := nu_pos bg; positivity
  have b : 0 < d0 := by norm_num [d0]
  have e : d0 ≤ 1 := by norm_num [d0]
  unfold baseExp
  refine ⟨?_,by linarith only [p,s,e]⟩
  by_cases z : g = 0
  · obtain ⟨h,j,k⟩ := omit_zero t z
    rw [gain,win,if_pos z,if_pos z,h,j,k]
    push_cast
    linarith only [dg_rank bg h₀,dg_pos bg h₀]
  rw [gain,win,if_neg z,if_neg z]
  split <;> linarith only [s,b,e]

lemma rank_five (bg : Background) (he : 0 < err) (u : g < 5*Kstar bg) :
    -(1/10:ℝ) < rankThreshold (Kstar bg) (dRank bg err) g := by
  have a : 1 ≤ Kstar bg := le_trans (by decide) (Kstar_ge bg)
  have p : 0 < (Kstar bg:ℝ) := by exact_mod_cast a
  rcases le_total (Kstar bg) g with l|l
  · rw [rankThreshold_eq_top _ a _ _ l]
    have v : 0 < (g:ℝ) := by exact_mod_cast (a.trans l)
    have r : (g:ℝ)/(Kstar bg:ℝ) < 5 := (div_lt_iff₀ p).mpr (by exact_mod_cast u)
    have t := Real.log_le_sub_one_of_pos (div_pos v p)
    norm_num [rankXi]
    linarith only [r,t]
  have h := dRank_pos bg he
  rw [rankThreshold,if_pos l]
  have k : (1+dRank bg err+1/20)*g/Kstar bg ≤ 1+dRank bg err+1/20 :=
    (div_le_iff₀ p).mpr (mul_le_mul_of_nonneg_left (by exact_mod_cast l) (by positivity))
  linarith only [k]

def slope (bg : Background) (err : ℝ) := min (dRank bg err / 2) (d0/4)

lemma slope_pos (bg : Background) (he : 0 < err) : 0 < slope bg err :=
  lt_min (half_pos (dRank_pos bg he)) (by norm_num [d0])

lemma net_margin (bg : Background) (he : 0 < err) (u : g < 5*Kstar bg) :
    win bg err g + dRank bg err / 4 + slope bg err ≤ rankThreshold (Kstar bg) (dRank bg err) g := by
  have a : dRank bg err ≤ d0/6800 := (rank_le_lam bg he).trans (lam_ranks bg).2
  have h₁ : slope bg err ≤ dRank bg err / 2 := min_le_left ..
  have h₂ : slope bg err ≤ d0 / 4 := min_le_right ..
  by_cases z : g = 0
  · subst g
    rw [rankThreshold,if_pos (Nat.zero_le _),win,if_pos rfl,Nat.cast_zero,mul_zero,zero_div]
    linarith only [h₁]
  rw [win,if_neg z]
  split
  next m => linarith only [a,h₂,rank_small bg he m,show 0 < d0 by norm_num [d0]]
  linarith only [a,h₂,rank_five bg he u,show d0 ≤ 1 by norm_num [d0]]

end
end NewtonI.Plain
