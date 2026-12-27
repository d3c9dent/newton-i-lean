import NewtonI.Restore.Fee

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

def growth (bg : Background) (U : ℝ) :=
  Real.exp ((1+bg.H) * (1 + U*bg.T + 2*(Gcut bg:ℝ) + 1))

lemma origin_eq (h : Matches bg A A.n) (U : ℝ) :
    originCost bg A U = growth bg U := by
  rw [originCost,rate,h.2.1,h.2.2.1]; rfl

def coefficient (bg : Background) (U C : ℝ) :=
  2*(1+growth bg U * (((2*(Gcut bg):ℕ):ℝ)*((2+2*bg.M)*C)))

lemma coeff_pos (bg : Background) (U : ℝ) (c : 0 ≤ C) :
    0 < coefficient bg U C := by
  have a := bg.hM
  unfold coefficient growth
  positivity

lemma maximum (P Q : Trial A) (x : H.verts) :
    ∃ i : H.verts, ∃ s ∈ P.commonSet Q, Held P Q H.verts (phase P Q i s) := by
  have ex (i : H.verts) : ∃ s ∈ P.commonSet Q, IsMaxOn (phase P Q i) (P.commonSet Q) s :=
    isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr (P.common_zero Q)) (phase_c P Q i)
  choose t ht h using ex
  obtain ⟨i,_,l⟩ := Finset.exists_max_image Finset.univ (fun i : H.verts => phase P Q i (t i))
    ⟨x,Finset.mem_univ _⟩
  exact ⟨i,t i,ht i,fun j hj s hs => (h ⟨j,hj⟩ hs).trans (l ⟨j,hj⟩ (Finset.mem_univ _))⟩

theorem recover (a : Ready P ch Mp C₀ p l u t₀) (b : Ready Q ch Mp C₀ p l u t₀)
    (s : Tuned bg ch Mp C₀ A.n) (g : ReadSame P Q (gaugeAt p l u t₀) x)
    (cells : Cells P Q p) (angles : SameAngles P Q bg p (remaining p))
    (h : Room P bg p.i (trackCost bg Mp ch.B) ch.c)
    (bulk : ∃ G C, P.BulkBounds G C ∧ Q.BulkBounds G C) (hd : Band bg d) (rate : AtRate bg p l d)
    (root : p.z x = x) (c : 0 ≤ C) (close : Close P Q p u (C*coarse P.N d)) :
    Held P Q H.verts (coefficient bg (trackCost bg Mp ch.B) C * coarse P.N d) := by
  obtain ⟨j,t,ht,r⟩ := maximum P Q x
  have y := phase_nn P Q j t
  have q := transfer_fee a b s g cells angles h bulk hd rate y r
  have z : 0 ≤ transferFee bg p P.N d (phase P Q j t) :=
    mul_nonneg (pow_nonneg (by linarith [h.min]) _) (reg_nn P bg p d y)
  have cc : 0 ≤ (2+2*A.M)*(C*coarse P.N d) :=
    mul_nonneg (by linarith [A.mass]) (mul_nonneg c (Real.rpow_nonneg P.nn.le _))
  have w := reach_of_ready a b g root z q cc (uncast a close) j ht
  rw [mul_add] at w
  have l := w.trans (add_le_add_left (price_reach h a.script.valid.1 hd.1 y) _)
  rw [origin_eq h.charge.2.2.2,h.charge.2.2.2.2.2.2.1] at l
  intro i hi t' ht'
  exact (r i hi t' ht').trans (by unfold coefficient; linarith only [l])

theorem recover_with_fee (a : Ready P ch Mp C₀ p l u t₀) (b : Ready Q ch Mp C₀ p l u t₀)
    (s : Tuned bg ch Mp C₀ A.n) (g : ReadSame P Q (gaugeAt p l u t₀) x)
    (cells : Cells P Q p) (angles : SameAngles P Q bg p (remaining p))
    (h : Room P bg p.i (trackCost bg Mp ch.B) ch.c)
    (bulk : ∃ G C, P.BulkBounds G C ∧ Q.BulkBounds G C) (hd : Band bg d) (rate : AtRate bg p l d)
    (root : p.z x = x) (c : 0 ≤ C) (close : Close P Q p u (C*coarse P.N d)) :
    let Y := coefficient bg (trackCost bg Mp ch.B) C * coarse P.N d
    Held P Q H.verts Y ∧ Residual P Q H (transferFee bg p P.N d Y) := by
  have y := recover a b s g cells angles h bulk hd rate root c close
  exact ⟨y,transfer_fee a b s g cells angles h bulk hd rate
    (mul_nonneg (coeff_pos bg _ c).le (Real.rpow_nonneg P.nn.le _)) y⟩
end
end NewtonI.Restore


