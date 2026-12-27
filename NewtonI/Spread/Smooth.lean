import NewtonI.Coarse.Accuracy
import NewtonI.Spread.Flow

open Filter Set Function MeasureTheory Metric SimpleGraph
open scoped ENNReal NNReal Interval Topology Sym2 Classical
open CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section3
namespace NewtonI.Coarse.Smooth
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
lemma residual (Y : RoughLeg B.interval D.value 0) (a : Field A B D) (u : ∀ r ∈ P.P.J, ‖Restore.dev P i r‖ ≤ W)
    (hs : s ∈ P.P.J) (ht : t ∈ P.P.J) :
    ‖(P.P.V i t-Y.v t) - (P.P.V i s-Y.v s) - ∫ r in s..t, gapF P i Y r‖ ≤
      2*W := by
  have sub := a.incl P
  have b := Y.field_integrable _ (sub hs) _ (sub ht)
  have d := (P.P.cE i).mono (uIcc_subset_Icc hs ht)
  have eq := Y.v_equation _ (sub hs) _ (sub ht)
  simp only [Pi.zero_apply,add_zero] at eq
  unfold gapF
  rw [intervalIntegral.integral_sub d.intervalIntegrable b]
  have v := (norm_sub_le ..).trans (add_le_add (u _ ht) (u _ hs))
  rw [Restore.dev_inc P i hs ht,←two_mul] at v
  convert v using 2
  rw [sub_sub_sub_comm (P.P.V _ _),eq]
  abel

lemma advance (Y : RoughLeg B.interval D.value 0) (a : Field A B D) (u : ∀ r ∈ P.P.J, ‖Restore.dev P i r‖ ≤ W)
    (hs : s ∈ P.P.J) (ht : t ∈ P.P.J) :
    errAt P i Y t ≤ Real.exp (Restore.rate A * |t-s|) *
      (errAt P i Y s + 2*W) := by
  have sub := a.incl P
  have vx := P.P.cV i
  have vy := Y.continuous_v.mono sub
  have ec : ContinuousOn (errAt P i Y) P.P.J :=
    ((P.P.cX i).sub (Y.continuous_x.mono sub)).norm.add (vx.sub vy).norm
  rw [mul_comm]
  have p := (norm_nonneg _).trans (u s hs)
  refine rough_gronwall_unordered hs (Restore.rate_nn A)
    (add_nonneg (err_nn ..) (by positivity)) ec ?_ _ ht
  intro r h
  have arc := (uIoc_subset_uIcc (a:=s) (b:=r)).trans (uIcc_subset_Icc hs h)
  have g : IntervalIntegrable (gapF P i Y) volume s r :=
    ((P.P.cE i).mono (uIcc_subset_Icc hs h)).intervalIntegrable.sub
      (Y.field_integrable _ (sub hs) _ (sub h))
  have j := intervalIntegrable_iff.mp g.norm
  have k := ((vx.sub vy).norm.integrableOn_compact (μ:=volume) isCompact_Icc).mono_set arc
  have v := (ec.integrableOn_compact (μ:=volume) isCompact_Icc).mono_set arc
  simp only [Pi.sub_apply] at k
  have b : (∫ w in Set.uIoc s r, ‖P.P.V i w - Y.v w‖) + (∫ w in Set.uIoc s r, ‖gapF P i Y w‖) ≤
      ∫ w in Set.uIoc s r, Restore.rate A * errAt P i Y w := by
    rw [←integral_add k j]
    apply setIntegral_mono_on (k.add j) (v.const_mul _) measurableSet_uIoc
    intro w hw
    have z := P.P.full (arc hw)
    have l : ‖gapF P i Y w‖ ≤ A.H*‖P.P.X i w-Y.x w‖ := by
      rw [gapF,a.pos _ z]
      exact Tube.field_lip A.field z _ _
    simp only [Pi.add_apply,errAt,Restore.rate]
    linarith only [l,norm_nonneg (P.P.X i w-Y.x w),mul_nonneg A.field.nn (norm_nonneg (P.P.V i w-Y.v w))]
  have dx : P.P.X i r - P.P.X i s = ∫ w in s..r, P.P.V i w :=
    (Linear.segment_ftc (x:=P.P.X i)
      (fun w hw => (P.P.regular.dx (uIcc_subset_Icc hs h hw) i).hasDerivWithinAt)
      (vx.mono (uIcc_subset_Icc hs h))).symm
  have d := Kick.diff_increment vx vy hs h dx (Y.x_equation _ (sub hs) _ (sub h))
  have e := Smooth.residual Y a u hs h
  have q := (norm_le_norm_sub_add ..).trans (add_le_add e
    intervalIntegral.norm_integral_le_integral_norm_uIoc)
  unfold errAt at *
  linarith only [d,q,b,norm_le_norm_sub_add (P.P.V i r-Y.v r) (P.P.V i s-Y.v s)]

variable (Y₀ : RoughLeg B.interval D.value 0)
lemma negative_v (a : Field A B D)
    (hs : s ∈ B.interval) (z : s ≤ 0) : Y₀.v s = Y₀.v 0 := by
  have y : (∫ r in s..(0:ℝ), D.value r (Y₀.x r) + (0 : ℝ → R3) r) = ∫ _ in s..(0:ℝ), (0:R3) := by
    apply intervalIntegral.integral_congr_Ioo_of_le z
    intro t ht
    simp only [a.neg _ ht.2,Pi.zero_apply,add_zero]
  rw [←Y₀.v_equation s hs 0 (B.zero),intervalIntegral.integral_zero] at y
  exact (sub_eq_zero.mp y).symm

lemma free_leg (a : Field A B D)
    (hs : s ∈ B.interval) : vector Y₀ s = castPin s (vector Y₀ (max s 0)) := by
  rcases le_total 0 s with y|y
  · simp [max_eq_left y,castPin,min_eq_right y,vector]
  have j : (∫ r in s..(0:ℝ), Y₀.v r) = (∫ _ in s..(0:ℝ), Y₀.v 0) :=
    intervalIntegral.integral_congr (by
      intro t ht
      exact Smooth.negative_v Y₀ a (uIcc_subset_Icc hs (B.zero) ht) (ht.2.trans (max_le y le_rfl)))
  rw [←Y₀.x_equation _ hs _ (B.zero),intervalIntegral.integral_const,zero_sub,neg_smul] at j
  simp only [vector,castPin,max_eq_right y,min_eq_left y,Smooth.negative_v Y₀ a hs y]
  exact Prod.ext (by change Y₀.x s = _; rw [sub_eq_iff_eq_add] at j; rw [j]; abel_nf) rfl

variable (Y₁ : RoughLeg B.interval D.value 0)
lemma along (ht : B.T ≤ 1) (a : Field A B D)
    (hs : s ∈ B.interval) (d : ‖(vector Y₁ s-vector Y₀ s) - Restore.segment P i₁ i₀ s‖ ≤ R) :
    errAt P i₁ Y₁ (max s 0) ≤ errAt P i₀ Y₀ (max s 0) + 4*R := by
  have h : -1 ≤ s := (neg_le_neg (B.span.trans ht)).trans hs.1
  rw [Smooth.free_leg Y₀ a hs,Smooth.free_leg Y₁ a hs,←Kick.cast_sub,Restore.segment] at d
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
end NewtonI.Coarse.Smooth


