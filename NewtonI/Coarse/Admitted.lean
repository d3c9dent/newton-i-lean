import NewtonI.Coarse.Marks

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

variable {z₂ : Phases (Ed q) × PhasePoint}
  {F₁ : H.verts → ℝ → R3}
  {Y₁ : ∀ y, RoughLeg B.interval D.value (F₁ y)}
  {data : RoughFieldData B.Tbar B.T}
  {W Z : ℝ}
abbrev turn (r : RoughPin) : RoughPin := (r.1,-r.2)

lemma turn_speed (B : Kit) (r : RoughPin) : B.U.speed (turn r) = B.U.speed r :=
  B.U.speed_spin (-ContinuousLinearMap.id ℝ R3) (fun x => norm_neg x) r

lemma turn_force (B : Kit) (r : RoughPin) : B.U.force (turn r) = -B.U.force r :=
  funext (B.U.flip r)

lemma turn_kick (B : Kit) (r : RoughPin) (s : ℝ) :
    roughKick B.U.force s (turn r) = -roughKick B.U.force s r := by
  unfold roughKick
  simp only [turn_force,Pi.neg_apply,intervalIntegral.integral_neg,smul_neg,turn,
    Prod.snd_neg,neg_add_rev,add_comm]

lemma turn_admitted {r : RoughPin} {N : ℝ} (a : r ∈ admitted B N) :
    turn r ∈ admitted B N := by
  have ma : mass B (turn r) = mass B r := by
    simp only [mass,turn_force,Pi.neg_apply,norm_neg]
  have ta : tail B (Predict.width N) (turn r) = tail B (Predict.width N) r := by
    simp only [tail,turn_force,Pi.neg_apply,norm_neg,Kick.far,turn]
  refine ⟨a.1,?_,fun h => ?_⟩
  · rw [turn_speed,ma]
    simpa only [turn,Prod.fst_neg,Prod.snd_neg,norm_neg] using a.2.1
  rw [turn_speed,ta,turn_kick,turn_kick,norm_neg,norm_neg]
  exact a.2.2 h

lemma approved (b : B.T = A.T) (c : W^4 ≤ B.C)
    (r : Predict.Prediction B.U P e t W) : Predict.token P e t ∈ admitted B P.N := by
  let pin := Predict.token P e t
  have f := (B.U.force_int pin).norm
  have w : 0 < Predict.width P.N := Real.rpow_pos_of_pos P.nn _
  have h : Predict.width P.N ≤ roughDelta P.N :=
    Real.rpow_le_rpow_of_exponent_le P.one (by norm_num)
  obtain ⟨lb,ub⟩ := r.time
  refine ⟨⟨by change -roughDelta P.N ≤ t;linarith only [lb,h,w],ub.trans_eq b.symm⟩,?_,?_⟩
  · have m : mass B pin ≤ ∫ u, ‖B.U.force pin u‖ :=
      setIntegral_le_integral f (Eventually.of_forall fun _ => norm_nonneg _)
    exact (add_le_add le_rfl m).trans (r.data.trans
      (mul_le_mul_of_nonneg_right c (B.U.speed_pos _).le))
  rintro ⟨(l : roughDelta P.N ≤ t),(u : t ≤ B.T - roughDelta P.N)⟩
  have g : max t 0 = t := max_eq_left (w.le.trans (h.trans l))
  have kick (s : ℝ) (hs : |s| ≤ Predict.width P.N) : B.U.speed pin / B.C ≤
      ‖roughKick B.U.force s pin‖ := by
    apply (div_le_self (B.U.speed_pos _).le B.bound).trans
    have t' : t+s ∈ A.I := by
      rw [b] at u
      obtain ⟨v₁,v₂⟩ := abs_le.mp hs
      exact ⟨by linarith only [l,v₁,h],by linarith only [u,v₂,h]⟩
    have y := r.side _ t'
    rw [g] at y
    exact y
  refine ⟨?_,kick _ (abs_of_pos w).le,kick _ (by rw [abs_neg,abs_of_pos w])⟩
  have m := r.tail
  rw [g] at m
  have sub : Kick.far B.Tbar B.T (Predict.width P.N) pin ⊆ {r | Predict.width P.N ≤ |r-t|} := fun _ h => h.2
  exact (setIntegral_mono_set f.integrableOn (Eventually.of_forall (fun _ => norm_nonneg _))
    (show Kick.far B.Tbar B.T (Predict.width P.N) pin ≤ᵐ[volume] {r | Predict.width P.N ≤ |r-t|} from Eventually.of_forall (fun _ h => sub h))).trans (m.trans
      (le_mul_of_one_le_left w.le B.bound))


end
end NewtonI.Coarse


