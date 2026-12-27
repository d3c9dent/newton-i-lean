import NewtonI.Coarse.Flow

open Filter Set Function MeasureTheory Metric SimpleGraph
open scoped ENNReal NNReal Interval Topology Sym2 Classical
open CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section3
namespace NewtonI.Coarse
noncomputable section
set_option maxHeartbeats 2100000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 6600
set_option synthInstance.maxHeartbeats 95000
open TreeVolume CoulombR3.Section3.Coordinates CoulombR3.Section3.Coordinates.Range
open Reduction.Blocks Replay
attribute [local instance high] Replay.liveEq

open NewtonI.Particles Physical Physical.Trial
open NewtonI.Coordinates NewtonI.Tree Physical.PinLedger Physical.SyncPin Timing
open NewtonI.Tree.PriceData
variable {A : Cover.Family} {P Q : Trial A}
  {bg : Physical.Background} {err C₀ : ℝ} {h₀ : 0 < err} {ch : FixedChoice bg err h₀}
  {Mp : ℕ} {H : Full A.n} {p : PinLedger.Plan H} {q : Branch H}
  {l : List (Replay.Move H.verts)} {u : PairId A.n → ℝ} {t₀ : H.verts → ℝ}
  {x y z : H.verts} {d a s C G K : ℝ} {L : Layout H.verts}
  {v : Times q} {o : Orientation q} {use : Set (Ed q)}
  {w : FixedLabels p} {tag : Set (Ed q)} {B : Kit}
  {j : Ed q} {e : Edge A.n} {i i₀ i₁ : Fin A.n} {t : ℝ}
  {σ : Finset (Ed q)} {tree : q.tree.IsTree} {away : Away o x}
  {g : H.verts → RoughPin} {D : RoughSpatialField} {z₃ : PhasePoint}
  {a₁ b₁ y₁ y₂ : H.verts}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.fine Pins.Powers.levels Sync.size

variable {f f' : ℝ → R3} {Y : RoughLeg B.interval D.value f} {Y' : RoughLeg B.interval D.value f'}
  {U : Predict.System} {N R Z W : ℝ} {u₁ : ℝ} {data : RoughFieldData B.Tbar B.T}
open Restoration (castPin)
variable (Y₀ : RoughLeg B.interval D.value f)
lemma negative_v (a : Field A B D) (u : Source P i₀ Z f)
    (hs : s ∈ B.interval) (z : s ≤ 0) : Y₀.v s = Y₀.v 0 := by
  have y : (∫ r in s..(0:ℝ), D.value r (Y₀.x r) + f r) = ∫ _ in s..(0:ℝ), (0:R3) := by
    apply intervalIntegral.integral_congr_Ioo_of_le z
    intro t ht
    simp only [a.neg _ ht.2,u.negative ht.2,Pi.zero_apply,add_zero]
  rw [←Y₀.v_equation s hs 0 (B.zero),intervalIntegral.integral_zero] at y
  exact (sub_eq_zero.mp y).symm

lemma free_leg (a : Field A B D) (u : Source P i₀ Z f)
    (hs : s ∈ B.interval) : vector Y₀ s = castPin s (vector Y₀ (max s 0)) := by
  rcases le_total 0 s with y|y
  · simp [max_eq_left y,castPin,min_eq_right y,vector]
  have j : (∫ r in s..(0:ℝ), Y₀.v r) = (∫ _ in s..(0:ℝ), Y₀.v 0) :=
    intervalIntegral.integral_congr (by
      intro t ht
      exact negative_v Y₀ a u (uIcc_subset_Icc hs (B.zero) ht) (ht.2.trans (max_le y le_rfl)))
  rw [←Y₀.x_equation _ hs _ (B.zero),intervalIntegral.integral_const,zero_sub,neg_smul] at j
  simp only [vector,castPin,max_eq_right y,min_eq_left y,negative_v Y₀ a u hs y]
  exact Prod.ext (by change Y₀.x s = _; rw [sub_eq_iff_eq_add] at j; rw [j]; abel_nf) rfl

variable (Y₁ : RoughLeg B.interval D.value f')
lemma along (ht : B.T ≤ 1) (a : Field A B D) (u : Source P i₀ Z f) (v : Source P i₁ Z f')
    (hs : s ∈ B.interval) (d : ‖(vector Y₁ s-vector Y₀ s) - Restore.segment P i₁ i₀ s‖ ≤ R) :
    errAt P i₁ Y₁ (max s 0) ≤ errAt P i₀ Y₀ (max s 0) + 4*R := by
  have h : -1 ≤ s := (neg_le_neg (B.span.trans ht)).trans hs.1
  rw [free_leg Y₀ a u hs,free_leg Y₁ a v hs,←Kick.cast_sub,Restore.segment] at d
  have e := (Kick.shear_gap s _ _ h).trans (mul_le_mul_of_nonneg_left d (by norm_num))
  rw [Prod.norm_def] at e
  let t := max s 0
  have x : ‖(P.P.X i₁ t - Y₁.x t) - (P.P.X i₀ t - Y₀.x t)‖ ≤ 2*R := by
    rw [show (P.P.X i₁ t-Y₁.x t)-(P.P.X i₀ t-Y₀.x t) =
      (P.P.X i₁ t-P.P.X i₀ t)-(Y₁.x t-Y₀.x t) by abel,norm_sub_rev]
    exact (max_le_iff.mp e).1
  have y : ‖(P.P.V i₁ t - Y₁.v t) - (P.P.V i₀ t - Y₀.v t)‖ ≤ 2*R := by
    rw [show (P.P.V i₁ t-Y₁.v t)-(P.P.V i₀ t-Y₀.v t) =
      (P.P.V i₁ t-P.P.V i₀ t)-(Y₁.v t-Y₀.v t) by abel,norm_sub_rev]
    exact (max_le_iff.mp e).2
  change errAt P i₁ Y₁ t ≤ errAt P i₀ Y₀ t + 4*R
  unfold errAt
  linarith only [x,y,norm_le_norm_sub_add (P.P.X i₁ t-Y₁.x t) (P.P.X i₀ t-Y₀.x t),
    norm_le_norm_sub_add (P.P.V i₁ t-Y₁.v t) (P.P.V i₀ t-Y₀.v t)]

end
end NewtonI.Coarse
