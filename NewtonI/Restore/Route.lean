import NewtonI.Restore.Reach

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

abbrev spanning (p : PinLedger.Plan H) := restoreBridges H.coe p.L

lemma route_of_ready (a : Ready P ch Mp C₀ p l u t₀) (b : Ready Q ch Mp C₀ p l u t₀)
    (g : ReadSame P Q (gaugeAt p l u t₀) x) :
    Route bg P Q p u (gaugeAt p l u t₀) (trackCost bg Mp ch.B) (100 * ch.c * Real.log P.N) := by
  refine ⟨?_,a.fits b,a.script.valid.2.2.2.2.2.2.1,?_,(NewtonI.Coordinates.support a.script.valid).2.2,
    card_limit a.selected ch.hc,a.tracks,fixed g a.script.basis⟩
  · intro i j aij
    exact ⟨le_max_right ..,_root_.max_le (cap_common a.atTime b.atTime s(i.val,j.val) aij)
      (P.common_zero Q)⟩
  exact pair_limit a.script.valid a.selected (ranks_g bg err h₀) le_rfl

lemma reach_of_ready (a : Ready P ch Mp C₀ p l u t₀) (b : Ready Q ch Mp C₀ p l u t₀)
    (g : ReadSame P Q (gaugeAt p l u t₀) x) (root : p.z x = x)
    (d₀ : 0 ≤ D) (r : Residual P Q H D) (cc : 0 ≤ C)
    (cross : Bridges P Q p u (spanning p) C) (y : H.verts) (hu : u₀ ∈ P.commonSet Q) :
    phase P Q y u₀ ≤ originCost bg A (trackCost bg Mp ch.B) *
       (2*(100 * ch.c * Real.log P.N + 1)*D+((2*(Gcut bg):ℕ):ℝ)*C) := by
  have m := a.script.basis (u:=u) (t₀:=t₀)
  exact (route_of_ready a b g).reach d₀ r cc (restoreBridges_le ..)
    a.script.valid.2.2.2.2.2.2.2.2.1.connected cross ⟨le_max_right ..,(a.fits b) x⟩
    (read_root g (m.root_iff.mpr root)) y hu
end
end NewtonI.Restore

