import NewtonI.Seed.Front
import NewtonI.Seed.Clip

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
variable {e : Edge A.n} {i : Ed q}
  {X : Sample A.n → Trial A} {E : Set (Sample A.n)} {δ : ℝ} {σ : Arc.Parameters}

variable {I J : Full A.n} {t : Pass bg h₀ H} {d : Badge A t}
variable {v₁ : TreeVolume.Times t.q} {e₁ : Sym2 t.J.verts}
open Specification (Route delta extra inverseTree inflate)
variable {y : Sample A.n} {U : Set (Pins.Times A.n)}
variable {r : Bid A t.q} {tm : Timer t}
variable {Z : Set (TreeVolume.Config (Ed t.q))} {z : TreeVolume.Config (Ed t.q)}
open Coarse
open FirstEquality (power)
open Specification (focus Core focus_meas slicePins combine project_combine PinsOut PinsIn extendIn)
variable {F : NewtonBackground} {J₀ : ℝ≥0∞}

open Specification (save insideCost)

def target (t : Pass bg h₀ H) :=
  -1 - 9*seedTau bg - 12 * rate bg t.cut * insideCost t.q t.J

def win (bg : Background) := -8 * seedTau bg

lemma slice_tol (t : Pass bg h₀ H) :
    sliceExp bg err * (slots t).card + sliceExp bg err * bridges t.q ≤
      3 * Physical.eps bg err := by
  have h : ((slots t).card:ℝ) ≤ (Gcut bg:ℝ) := by
    exact_mod_cast (show (slots t).card ≤ Gcut bg by have := slots_rank t;omega)
  have l : (bridges t.q:ℝ) ≤ 2 * (Gcut bg:ℝ) := by
    exact_mod_cast (show bridges t.q ≤ 2 * Gcut bg from t.bridges)
  have p := (slice_pos bg h₀).le
  linarith only [mul_le_mul_of_nonneg_left h p,mul_le_mul_of_nonneg_left l p,slice_le bg h₀]

lemma dg_small (bg : Background) (h : 0 < err) : dg bg err ≤ Physical.eps bg err := by
  have z := mul_le_mul_of_nonneg_right Fpow_ge (dg_pos bg h).le
  linarith only [dg_eps bg h,z,dg_pos bg h]

lemma base_excess (t : Pass bg h₀ H) :
    baseExp t ≤ 1+8*Physical.eps bg err + (alpha bg + zeta bg)*(level t:ℝ) +
      12*rate bg t.cut*bridges t.q := by
  unfold baseExp
  linarith only [slice_tol t,dg_small bg h₀]

lemma seed_overhead (t : Pass bg h₀ H) :
    (alpha bg + zeta bg)*(level t:ℝ) + 12*rate bg t.cut*bridges t.q ≤ d0 / 2 := by
  have p : 0 ≤ alpha bg + zeta bg := by unfold zeta;have := alpha_pos bg;have := lam_pos bg;positivity
  have e : (level t:ℝ) ≤ (Gcut bg:ℝ) := by exact_mod_cast
    (show level t ≤ Gcut bg from t.scant.le)
  have k : (bridges t.q:ℝ) ≤ 2 * (Gcut bg:ℝ) := by
    exact_mod_cast (show bridges t.q ≤ 2 * Gcut bg from t.bridges)
  have g := mul_le_mul_of_nonneg_right (rate_band bg t.cut).2
    (Nat.cast_nonneg (α:=ℝ) (bridges t.q))
  have d : 0 < d0 := by norm_num [d0]
  linarith only [g,mul_le_mul_of_nonneg_left e p,mul_le_mul_of_nonneg_left k (lam_pos bg).le,
    alpha_coarse bg,d,lam_coarse bg,
    mul_nonneg (show 0 ≤ zeta bg by unfold zeta;have := lam_pos bg; positivity)
      (Nat.cast_nonneg (α:=ℝ) (Gcut bg))]

lemma winning (t : Pass bg h₀ H) :
    baseExp t + (-save (level t) + target t) ≤ win bg ∧
      baseExp t + (3 * dg bg err / 2 + ceiling bg) ≤ 2 + ceiling bg := by
  have p : 8*Physical.eps bg err ≤ seedTau bg := by
    have t := eps_seed bg h₀
    unfold seedEta at t
    linarith only [t,seedTau_pos bg]
  constructor
  · have y := base_excess t
    unfold win target save
    split
    · rename_i h
      rw [h,Nat.cast_zero,mul_zero,t.balanced h] at y
      linarith only [y,p]
    have z : 0 ≤ rate bg t.cut := (Restore.bPlus_pos bg).le.trans (rate_band bg t.cut).1
    have m : 0 ≤ 12 * rate bg t.cut * insideCost t.q t.J := by positivity
    have e : roughD0 = d0 := rfl
    linarith only [y,p,m,e,seed_overhead t]
  have d : d0 ≤ 1/10 := by norm_num [d0]
  linarith only [d,base_excess t,seed_overhead t,dg_small bg h₀,eps_small bg h₀]

end
end NewtonI.Seed

