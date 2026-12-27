import NewtonI.Seed.Rent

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
variable {y : Sample A.n} {U : Set (Pins.Times A.n)} {b : ℝ≥0∞}
variable {r : Bid A t.q} {tm : Timer t}
variable {Z : Set (TreeVolume.Config (Ed t.q))} {z : TreeVolume.Config (Ed t.q)}
open Coarse
open FirstEquality (power)
open Specification (focus Core focus_meas slicePins combine project_combine PinsOut PinsIn extendIn)
variable {F : NewtonBackground} {J₀ : ℝ≥0∞}

def sliceExp (bg : Background) (err : ℝ) := Physical.eps bg err / ((Gcut bg:ℝ)+1)

lemma slice_pos (bg : Background) (h : 0 < err) : 0 < sliceExp bg err :=
  div_pos (eps_pos bg h) (by positivity)

lemma slice_le (bg : Background) (h : 0 < err) :
    sliceExp bg err * Gcut bg ≤ Physical.eps bg err := by
  have e : sliceExp bg err * ((Gcut bg:ℝ)+1) = Physical.eps bg err :=
    div_mul_cancel₀ _ (by positivity)
  linarith only [e,slice_pos bg h]

lemma seed_budget (bg : Background) (h : 0 < err) :
    kappa bg err * seedPower bg < Physical.eps bg err :=
  ((lt_div_iff₀ (seedPower_pos bg)).mp
    ((halfPos_lt (ledgerCap_pos bg h)).trans_le (min_le_right _ _))).trans_le (xi_le_eps bg h)

lemma slice_budget (bg : Background) (h : 0 < err) :
    kappa bg err * ledgerPower bg ≤ sliceExp bg err := by
  have p : (1:ℝ) ≤ (Gcut bg:ℝ)+1 := le_add_of_nonneg_left (by positivity)
  have t : (1:ℝ) ≤ ((seedLimit bg:ℝ)+1)^2 := one_le_pow₀ (le_add_of_nonneg_left (by positivity))
  have le : (Gcut bg:ℝ)+1 ≤ ((seedLimit bg:ℝ)+1)^2 * ((Gcut bg:ℝ)+1)^2 :=
    (le_self_pow₀ p (by decide : (2:ℕ) ≠ 0)).trans
      (le_mul_of_one_le_left (by positivity) t)
  rw [sliceExp,le_div_iff₀ (by positivity),mul_assoc]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left le (ledgerPower_pos bg).le)
    (kappa_pos bg h).le).trans (seed_budget bg h).le

lemma slice_cover (bg : Background) (h : 0 < err) :
    kappa bg err * (60 * (bg.pTube:ℝ) + 6) ≤ sliceExp bg err / 2 := by
  have u : 2*(60 * (bg.pTube:ℝ) + 6) ≤ ledgerPower bg := by
    unfold ledgerPower;linarith [Nat.cast_nonneg (α:=ℝ) (Settings.power bg.p)]
  linarith only [slice_budget bg h,mul_le_mul_of_nonneg_left u (kappa_pos bg h).le]

lemma slice_boost (bg : Background) (h : 0 < err) :
    kappa bg err * (1 + 2 * (bg.p:ℝ)) ≤ sliceExp bg err / 4 := by
  have u : 4*(1+2*(bg.p:ℝ)) ≤ ledgerPower bg := by
    unfold ledgerPower Settings.power;push_cast;linarith
  linarith only [slice_budget bg h,mul_le_mul_of_nonneg_left u (kappa_pos bg h).le]

end
end NewtonI.Seed
