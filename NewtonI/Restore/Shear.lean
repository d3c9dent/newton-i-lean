import NewtonI.Restore.Route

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
open Restoration (castPin)

lemma back_window (P : Trial A) (e : Edge A.n) : (P.G.path e).d ≤ 2*A.M := by
  apply (min_le_right ..).trans
  rw [div_le_iff₀ (P.G.path e).QQ]
  rcases lt_or_ge (P.G.path e).Q 1 with q|q
  · exact (P.slow_q e q).trans (le_mul_of_one_le_left (P.G.path e).QQ.le (by linarith [A.mass]))
  exact (P.P.bounds P.init e.l e.r).1.trans
    (le_mul_of_one_le_right (by linarith [A.mass]) q)

lemma back_of_ready (a : Ready P ch Mp C₀ p l u t₀)
    (e : PairId A.n) (m : e ∈ H.edgeSet) : -(2*A.M) ≤ u e := by
  have q := a.atTime.span e m
  exact (neg_le_neg (back_window P _)).trans q.1

lemma backwards {s : ℝ} (m : -(2*A.M) ≤ s) (x y : PhasePoint) :
    ‖x.1-y.1‖ + ‖x.2-y.2‖ ≤ (2+2*A.M)*‖castPin s x - castPin s y‖ := by
  let r := castPin s x - castPin s y
  have a : ‖r.1‖ ≤ ‖r‖ := le_max_left ..
  have b : ‖r.2‖ ≤ ‖r‖ := le_max_right ..
  have u : 0 ≤ 2*A.M := by linarith [A.mass]
  have t : |min s 0| ≤ 2*A.M :=
    abs_le.mpr ⟨le_min m (neg_nonpos.mpr u),(min_le_right ..).trans u⟩
  let d := min s 0 • (x.2-y.2)
  have v : ‖d‖ ≤ 2*A.M*‖r‖ := by
    unfold d
    rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_mul t b (norm_nonneg _) u
  have e : x.1-y.1 = r.1 - d := by
    simp only [d,r,castPin,Prod.fst_sub,smul_sub]
    abel
  have p := (norm_sub_le ..).trans (add_le_add a v)
  rw [← e] at p
  exact (add_le_add p b).trans_eq (by change ‖r‖ + 2*A.M*‖r‖ + ‖r‖ = (2+2*A.M)*‖r‖; ring)

def segment (P : Trial A) (i j : Fin A.n) (t : ℝ) :=
  castPin t (P.P.z (max t 0) i-P.P.z (max t 0) j)

def Close (P Q : Trial A) (p : PinLedger.Plan H) (u : PairId A.n → ℝ) (K : ℝ) :=
  ∀ i j, (spanning p).Adj i j → ¬ p.U.Adj i j →
    ‖segment P i.val j.val (u s(i.val,j.val)) -
      segment Q i.val j.val (u s(i.val,j.val))‖ ≤ K

lemma uncast (a : Ready P ch Mp C₀ p l u t₀) (g : Close P Q p u C) :
    Bridges P Q p u (spanning p) ((2+2*A.M)*C) := by
  intro i j m q
  let t := u s(i.val,j.val)
  have tmin : -(2*A.M) ≤ t := back_of_ready a _ (restoreBridges_le _ _ m)
  have h := (backwards (A:=A) tmin (P.P.z (max t 0) i-P.P.z (max t 0) j)
    (Q.P.z (max t 0) i-Q.P.z (max t 0) j)).trans
    (mul_le_mul_of_nonneg_left (g i j m q) (by linarith [A.mass]))
  unfold rel X V
  rw [sub_sub_sub_comm,sub_sub_sub_comm (P.P.V i _)]
  exact h
end
end NewtonI.Restore
