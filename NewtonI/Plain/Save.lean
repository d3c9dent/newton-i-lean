import NewtonI.Plain.Reward
import CoulombR3.Section3.PlainMargin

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

def win (bg : Background) (err : ℝ) (g : ℕ) :=
  if g = 0 then 1 + dRank bg err/4 else if g < Kh bg then 1 - 3*d0/4 else -38

lemma high_exp (t : Entry bg h₀ g H) :
    4*dg bg err + lam bg * (slots t).card + zeta bg * (omitted t.q).card +
      25*lam bg * bridges t.q + 3*dg bg err/2 + 13*nu bg*Gcut bg ≤ d0/8 := by
  have a := slots_rank t
  have s : g < Gcut bg := t.small
  have e := (Nat.cast_le (α:=ℝ)).mpr
    (show (slots t).card + (omitted t.q).card ≤ Gcut bg by omega)
  push_cast at e
  have r := mul_le_mul_of_nonneg_left e (lam_pos bg).le
  have b : (bridges t.q : ℝ) ≤ 2 * (Gcut bg:ℝ) :=
    by exact_mod_cast (show bridges t.q ≤ 2 * Gcut bg from t.bridges)
  have v := mul_le_mul_of_nonneg_left b (lam_pos bg).le
  have u := mul_nonneg (lam_pos bg).le (Nat.cast_nonneg (α:=ℝ) (slots t).card)
  have w := mul_nonneg (lam_pos bg).le (Gcut_pos bg).le
  obtain ⟨i,j⟩ := lam_ranks bg
  unfold nu zeta
  linarith only [r,v,u,w,i,j,dg_rank bg h₀,rank_le_lam bg h₀,dg_pos bg h₀]

lemma omit_zero (t : Entry bg h₀ g H) (h : g = 0) :
    (omitted t.q).card = 0 ∧ (slots t).card = 0 ∧ bridges t.q = 0 :=
  ⟨(Nat.add_eq_zero_iff.mp ((slots_rank t).trans h)).1,
    (Nat.add_eq_zero_iff.mp ((slots_rank t).trans h)).2,t.none h⟩

attribute [local irreducible] Kh Kstar

lemma rank_small (bg : Background) (he : 0 < err) (u : g < Kh bg) :
    1-d0/4 < rankThreshold (Kstar bg) (dRank bg err) g := by
  have b : 0 < d0 := by norm_num [d0]
  have k := (div_lt_iff₀ b).mp (Kstar_large bg).1
  have v : (g:ℝ) < Kh bg := by exact_mod_cast u
  have p : 0 < (Kstar bg:ℝ) := by have := Kstar_ge bg; positivity
  have q : d0 ≤ 1 := by norm_num [d0]
  have l : (g:ℝ) ≤ Kstar bg := by linarith only [v,k,p,mul_le_mul_of_nonneg_left q p.le]
  rw [rankThreshold,ite_eq_left (by exact_mod_cast l : g ≤ Kstar bg)]
  have z : (1+dRank bg err+1/20)*g/Kstar bg < d0/4 := by
    rw [div_lt_iff₀ p]
    have y := mul_le_mul_of_nonneg_right (show 1+dRank bg err+1/20 ≤ 2 by
      linarith [dRank_lt_tree bg he,dTree_lt_tenth bg he]) (Nat.cast_nonneg (α:=ℝ) g)
    linarith only [v,k,p,y]
  linarith only [z,dRank_pos bg he]

end
end NewtonI.Plain

