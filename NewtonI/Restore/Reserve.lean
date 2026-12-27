import NewtonI.Restore.Recover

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

def ceiling (bg : Background) : ℕ :=
  100 + Slow.basePower bg + (Slow.widthPower bg.p+1) + loadExponent (centrePow bg)

def margin (bg : Background) (err : ℝ) :=
  min err (d2 bg / ((ceiling bg:ℝ)+1))

lemma margin_pos (bg : Background) (h : 0 < err) : 0 < margin bg err :=
  lt_min h (div_pos (d2_pos bg) (by positivity))

def chosenError (bg : Background) (err : ℝ) :=
  pinErr bg (capError bg (margin bg err))
lemma chosen_pos (bg : Background) (h : 0 < err) : 0 < chosenError bg err :=
  pinErr_pos bg (capError_pos bg (margin_pos bg h))
lemma chosen_le (bg : Background) (err : ℝ) : chosenError bg err ≤ err :=
  (pinErr_le bg _).trans ((min_le_left _ _).trans (min_le_left _ _))

def Reserved (bg : Background) (err : ℝ) := kappa bg err * (ceiling bg:ℝ) ≤ d2 bg
lemma take_reserve (bg : Background) (h : 0 < err) : Reserved bg (chosenError bg err) := by
  have he := chosen_pos bg h
  have hj : 1 ≤ (Trial.jointPower bg.p:ℝ) := by
    have j : 0 < Trial.jointPower bg.p := by exact_mod_cast jointPower_pos bg
    exact_mod_cast j
  have kk := (le_mul_of_one_le_right (kappa_pos bg he).le hj).trans (kappa_joint bg he).le
  have t : chosenError bg err ≤ d2 bg / ((ceiling bg:ℝ)+1) :=
    (pinErr_le bg _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have k : kappa bg (chosenError bg err) ≤ d2 bg / ((ceiling bg:ℝ)+1) := by
    linarith only [kk,t,eps_err bg he,he]
  rw [le_div_iff₀ (by positivity)] at k
  unfold Reserved
  linarith only [k,kappa_pos bg he]

lemma price_of_reserve (hr : Reserved bg err) (v : P.q = qChoice bg err h₀)
    (hi : m ≤ (Gcut bg)) {j : ℕ} (hj : j ≤ ceiling bg) :
    A.b^j ≤ pinSize bg m P.N := by
  have w : A.b = P.N^kappa bg err := by rw [P.scale,v]; rfl
  have t := mul_le_mul_of_nonneg_left (Nat.cast_le (α:=ℝ) |>.mpr hj) (kappa_pos bg h₀).le
  rw [w,← Real.rpow_mul_natCast P.nn.le,pinSize]
  apply Real.rpow_le_rpow_of_exponent_le P.one
  unfold Reserved at hr
  linarith only [d2_pos bg,t,hr,pin_d2_small bg (Nat.succ_le_succ hi)]

lemma slow_size (bg : Background) (h : 0 < err) :
    ∀ᶠ n : ℕ in atTop, ∀ {A : Cover.Family}, Matches bg A n →
      ∀ P : Trial A, P.q = qChoice bg err h → Slow.charge bg A := by
  have t := (tendsto_rpow_atTop (kappa_pos bg h)).comp tendsto_natCast_atTop_atTop
  filter_upwards [t.eventually_ge_atTop 20000000000,t.eventually_ge_atTop bg.Rcov,
    (Real.tendsto_log_atTop.comp t).eventually_ge_atTop bg.H] with n b r l A a P v
  have q : A.b = (n:ℝ)^kappa bg err := by rw [P.scale,v,a.1]; rfl
  refine ⟨q.trans_ge b,?_,?_,by rw [a.1]; exact a⟩
  · rw [q,a.2.2.1]; exact l
  rw [q,a.2.2.2.2.2.1]
  exact r

end
end NewtonI.Restore
