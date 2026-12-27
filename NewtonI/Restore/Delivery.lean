import NewtonI.Restore.Treat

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
variable {bg : Background} {err C₀ : ℝ} {h : 0 < err} {ch : FixedChoice bg err h}
  {Mp : ℕ} {H : Full A.n} {p : PinLedger.Plan H}
  {l : List (Replay.Move H.verts)} {u : PairId A.n → ℝ} {t₀ : H.verts → ℝ}
  {x y' : H.verts} {D : ℝ}
variable {R₁ : Inputs P Q d D}
open Replay

def Residual (P Q : Trial A) (H : Full A.n) (r : ℝ) :=
  ∀ i : H.verts, ∀ t ∈ P.commonSet Q, ‖delta P Q i.val t‖ ≤ r

lemma Inputs.enlarge (a : Inputs P Q d D) (h : D ≤ r) : Inputs P Q d r :=
  ⟨a.p,a.q,a.same,a.bulk,a.budget.trans h,a.threshold,a.light.trans h⟩

theorem deliver (c : LocalData P Q bg p l u d D Y) (hd : D ≤ r)
    (ha : angleCost A.H (firstFee P.q.K D) Y (P.N^(-pinLevels bg p.i)) (loadPrice bg A.b) ≤ r)
    (hp : pairCost bg P (firstFee P.q.K D) Y (pinLevels bg (p.i+1)) ≤ r) :
    Residual P Q H (firstFee P.q.K r) := by
  intro i t ht
  have g := c.rows.enlarge hd
  have k (j : Fin A.n) (h : j ∈ row P Q i) : Small P Q i j r := by
    rcases c.classify i.property (mem h) with b|⟨l,a|a⟩
    · exact fun _ hu => (b _ hu).trans hd
    · exact fun _ hu => (c.slow (x:=i) (y':=⟨j,l⟩) a _ hu).trans hp
    exact fun _ hu => (c.matched (x:=i) (y':=⟨j,l⟩) a _ hu).trans ha
  refine (g.alone k ht).trans ?_
  unfold firstFee
  linarith only [g.nn]

end
end NewtonI.Restore
