import NewtonI.Restore.Price

open Filter Set Function MeasureTheory Metric
open scoped Topology ENNReal NNReal Classical Sym2
open CoulombR3.Section1
namespace NewtonI.Restore
noncomputable section
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 90000
open Particles Physical Physical.Trial
variable {A : Cover.Family} {P Q : Trial A}
  {s t r y z Z Y d u₀ : ℝ} {i j k : Fin A.n}

open CoulombR3.Section2 CoulombR3.Section3
open CoulombR3.Section3.Coordinates
open NewtonI.Coordinates SimpleGraph PinMoment Physical.PinLedger Physical.SyncPin Timing
open Sync Reduction.Blocks
variable {bg : Background} {err C₀ : ℝ} {h₀ : 0 < err} {ch : FixedChoice bg err h₀}
  {Mp : ℕ} {H : Full A.n} {p : PinLedger.Plan H}
  {l : List (Replay.Move H.verts)} {u : PairId A.n → ℝ} {t₀ : H.verts → ℝ}
  {x y' : H.verts} {D : ℝ}
variable {R₁ : Inputs P Q d D}
open Replay
open Restoration (stepTime length count_trail change_cost duration_cost linkAt no_repeat)
variable {L : Layout H.verts} {C U M s₀ : ℝ}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine Sync.size
variable {m j' : ℕ}

def bPlus (bg : Background) := pinB bg 0 0
def Band (bg : Background) (d : ℝ) := bPlus bg ≤ d ∧ d ≤ 2*lam bg
lemma zero_stage (bg : Background) : 0 < (stages bg) := by unfold stages Pins.Powers.count; omega
lemma bPlus_small (bg : Background) : bPlus bg < lam bg / 10 :=
  ((pinLimits bg).tests 0 (Nat.zero_le _) 0 (zero_stage bg)).2.2.2.2.1
lemma bPlus_pos (bg : Background) : 0 < bPlus bg :=
  ((pinLimits bg).tests 0 (Nat.zero_le _) 0 (zero_stage bg)).2.2.2.1
lemma usual (bg : Background) : Band bg (bPlus bg) :=
  ⟨le_rfl,by linarith only [bPlus_small bg,bPlus_pos bg]⟩
lemma prescribed (bg : Background) : Band bg (2*lam bg) :=
  ⟨(usual bg).2,le_rfl⟩

lemma pinB_le (bg : Background) (m j : ℕ) : pinB bg m j ≤ bPlus bg := by
  induction j with
  | zero =>
    unfold bPlus pinB Pins.Powers.wide
    exact div_le_div_of_nonneg_right ((pinLevels_strictAnti bg).antitone (Nat.zero_le m))
      (by norm_num)
  | succ j ih =>
    have q : 0 < Pins.Powers.smaller (Gcut bg) (alpha bg) (pinB bg m j) ∧
        Pins.Powers.smaller (Gcut bg) (alpha bg) (pinB bg m j) < pinB bg m j :=
      (Pins.Powers.smaller_bounds (alpha_pos bg)
        (Pins.Powers.wide_pos (alpha_pos bg) (pinLevels_pos bg m) (Gcut bg) j) (Gcut bg)).imp_right And.left
    have y : pinB bg m (j+1) = Pins.Powers.smaller (Gcut bg) (alpha bg) (pinB bg m j)/100000 := by
      unfold pinB Pins.Powers.wide
      rfl
    rw [y]
    linarith only [q.1,q.2,ih]

lemma gap_d (h : bPlus bg ≤ d) (hm : m ≤ (Gcut bg)) :
    100000*pinLevels bg (m+1) < d := by
  obtain ⟨a,b,_⟩ := pin_stage bg hm (zero_stage bg)
  exact (a.trans b).trans_le ((pinB_le bg m 0).trans h)
lemma gap_eps (h : bPlus bg ≤ d) (t : Tight bg err) : 2 * eps bg err ≤ d := by
  linarith only [gap_d h (show (Gcut bg) ≤ (Gcut bg) from le_rfl),t.reserve,pinLevels_pos bg ((Gcut bg)+1)]
lemma gap_nu (h : Band bg d) (hm : m ≤ (Gcut bg)) :
    -(1/3:ℝ)+pinLevels bg (m+1) ≤ -100*pinLevels bg (m+1) := by
  have l := lam_small bg
  norm_num at l
  linarith only [l,h.2,gap_d h.1 hm]

def pinSize (bg : Background) (m : ℕ) (N : ℝ) := N^pinLevels bg (m+1)
def primitive (N d : ℝ) := N^(-(1/2:ℝ)+d)
def coarse (N d : ℝ) := N^(-(1/2:ℝ)+3*d)
def localFee (bg : Background) (p : PinLedger.Plan H) (N d Y : ℝ) :=
  primitive N d + under bg p N Y
def transferFee (bg : Background) (p : PinLedger.Plan H) (N d Y : ℝ) :=
  pinSize bg p.i N ^ 11 * localFee bg p N d Y

end
end NewtonI.Restore
