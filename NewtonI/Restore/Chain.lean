import NewtonI.Restore.Gronwall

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
open Restoration hiding phase_nn transfer reach_time edge_cross chain rate_nn rate
variable {k₀ : ℕ} {M C s₀ : ℝ}

lemma reach_time {f : ℕ → ℝ} {j : ℕ} (a : r ∈ P.commonSet Q)
    (m : ∀ i < k₀, f i ∈ P.commonSet Q)
    (hi : j ≤ k₀) : stepTime r f j ∈ P.commonSet Q := by
  cases j with
  | zero => exact a
  | succ i => simpa [stepTime] using m i (by omega)

lemma edge_cross (P Q : Trial A) (i j : Fin A.n) (s : ℝ) :
    phase P Q j s ≤ phase P Q i s + rel P Q i j s := by
  change ‖X P Q j s‖ + ‖V P Q j s‖ ≤ (‖X P Q i s‖ + ‖V P Q i s‖) + _
  unfold rel
  rw [norm_sub_rev (X P Q i s),norm_sub_rev (V P Q i s)]
  linarith only [norm_le_norm_sub_add (X P Q j s) (X P Q i s),
    norm_le_norm_sub_add (V P Q j s) (V P Q i s)]

lemma chain
    (p : 0 ≤ D) (h : Residual P Q H D)
    (a : s₀ ∈ P.commonSet Q) (t : u₀ ∈ P.commonSet Q)
    (v : ℕ → H.verts) (f m : ℕ → ℝ)
    (y : phase P Q (v 0) s₀ = 0)
    (fi : ∀ i < k₀, f i ∈ P.commonSet Q)
    (cross : ∀ i < k₀, rel P Q (v i) (v (i+1)) (f i) ≤ m i)
    (len : ∑ i ∈ Finset.range k₀, length s₀ f i ≤ M)
    (cost : ∑ i ∈ Finset.range k₀, m i ≤ C) :
    phase P Q (v k₀) u₀ ≤ Real.exp (rate A*(M+1))* (2*((k₀:ℝ)+1)*D+C) := by
  let z := fun i => phase P Q (v i) (stepTime s₀ f i)
  have z₀ : z 0 = 0 := y
  have b (i) (hi : i < k₀) : 0 ≤ m i :=
    le_trans (by unfold rel; positivity) (cross i hi)
  have p' := rate_nn A
  have q := gronwall_chain_bound p' p k₀ z (length s₀ f) m z₀.ge (fun _ _ => abs_nonneg _) b
    (fun i hi => by
      have u := transfer p h (v i) (reach_time a fi hi.le) (fi i hi)
      have s : stepTime s₀ f (i+1) = f i := by simp [stepTime]
      unfold z
      rw [s]
      apply (edge_cross ..).trans
      apply add_le_add _ (cross i hi)
      apply u.trans
      exact le_rfl)
  rw [z₀,zero_add] at q
  have nn : 0 ≤ C := (Finset.sum_nonneg (fun i hi => b i (Finset.mem_range.mp hi))).trans cost
  have lg : 0 ≤ M := (Finset.sum_nonneg (fun i _ => abs_nonneg _)).trans len
  have cap := Real.one_le_exp (mul_nonneg p' lg)
  have ms := (Finset.sum_nonneg (s:=Finset.range k₀) (f:=m) (fun i hi => b i (Finset.mem_range.mp hi)))
  have q' : z k₀ ≤ Real.exp (rate A*M)*(2*(k₀:ℝ)*D+C) :=
    q.trans (mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left len p'))
      (add_le_add_right cost _) (by positivity) (Real.exp_pos _).le)
  have last := reach_time a fi (le_refl k₀)
  refine (transfer p h (v k₀) last t).trans ?_
  rw [mul_add (rate A),mul_one,Real.exp_add,mul_comm (Real.exp (rate A*M)),mul_assoc]
  apply mul_le_mul (Real.exp_le_exp.mpr (mul_le_of_le_one_right p'
    (Slow.dist_unit (Slow.unit P (P.common_left Q t)) (Slow.unit P (P.common_left Q last))))) _ (add_nonneg (phase_nn ..) (mul_nonneg (by norm_num) p)) (Real.exp_pos _).le
  change z k₀ + 2*D ≤ _
  linarith only [q',mul_le_mul_of_nonneg_right cap p,p]


end
end NewtonI.Restore
