import NewtonI.Occupy.Witness
import NewtonI.TwoChords.LedgerPrefix

open Set MeasureTheory Function Filter
open scoped Classical Topology NNReal ENNReal ContDiff Interval
namespace NewtonI.TwoChords.Residence
open CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section3 SimpleGraph CoulombR3.Section2.Sync TreeVolume
open NewtonI.Physical NewtonI.Physical.Trial NewtonI.Weights
open NewtonI.Coarse (phaseAt)
open NewtonI.Spread (Short shortTime)
open CoulombR3.Section3.TwoChords.Residence (geometric negative_time)

set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 95000
set_option maxRecDepth 4500

variable {B : Coarse.Kit} {L : RoughSpatialField} {data : RoughFieldData B.Tbar B.T}
    {A : Cover.Family} {P : Trial A} {e f g : Physical.Edge A.n} {i j z : Fin A.n}
    {V : Type} [Fintype V] [DecidableEq V] {n k m l : ℕ}
    {s t t' p q Q H W a b d C R J₀ K N M E T u v δ μ θ : ℝ}
    {X Y Z : ℝ → PhasePoint} {J : Set ℝ} {w : ℕ → ℝ} {α : ℝ≥0∞}
    {x₁ x₂ v₁ v₂ : R3} {bg : Physical.Background} {err : ℝ} {h₀ : 0 < err}

structure Moves (B : Coarse.Kit) (X : ℝ → PhasePoint) : Prop where
  cont : ContinuousOn X (B.interval)
  move : ∀ t ∈ B.interval, (X t).1-(X 0).1 = ∫ a in (0:ℝ)..t, (X a).2

lemma free (B : Coarse.Kit) (L : RoughSpatialField) (z : PhasePoint) :
    Moves B (path B L z) := by
  let F := L.flow (B.zero) (g:=fun _ => 0) integrableOn_zero
  have same (t) (ht : t ∈ B.interval) : path B L z t = F.atPhase z t := NewtonI.Lag.move_at ht _
  refine ⟨(F.continuousOn _).congr (fun t h => same t h),?_⟩
  intro t ht
  let φ r := L.phase (fun _ => 0) r (F.atPhase z r)
  have hint : IntegrableOn φ (B.interval) := L.phase_integrable integrableOn_zero (F.continuousOn z)
  have hi : IntervalIntegrable φ volume 0 t :=
    (hint.mono_set (uIcc_subset_Icc (B.zero) ht)).intervalIntegrable
  have hd : F.atPhase z t - F.atPhase z 0 = ∫ r in (0:ℝ)..t, φ r := by
    rw [F.equation z t ht,F.equation z 0 (B.zero),intervalIntegral.integral_same,
      add_zero,add_sub_cancel_left]
  let fst := ContinuousLinearMap.fst ℝ R3 R3
  have hD := congrArg fst hd
  change (F.atPhase z t).1 - (F.atPhase z 0).1 = fst _ at hD
  rw [same t ht,same 0 (B.zero),hD,←fst.intervalIntegral_comp_comm hi]
  apply intervalIntegral.integral_congr
  intro s hs
  dsimp only
  rw [same s (uIcc_subset_Icc (B.zero) ht hs)]
  rfl

namespace Moves
lemma int (x : Moves B X) (ht : t ∈ B.interval) (hs : s ∈ B.interval) :
    IntervalIntegrable (fun a => (X a).2) volume t s :=
  (x.cont.snd.mono (uIcc_subset_Icc ht hs)).intervalIntegrable

lemma delta (x : Moves B X) (ht : t ∈ B.interval) (hs : s ∈ B.interval) :
    (X t).1-(X s).1 = ∫ a in s..t, (X a).2 := by
  rw [← intervalIntegral.integral_interval_sub_left (x.int (B.zero) ht)
    (x.int (B.zero) hs),←x.move t ht,←x.move s hs,sub_sub_sub_cancel_right]

lemma past_of (x : Moves B X) (y : Moves B Y) (hs : s ∈ B.interval)
    (v : ∀ u ∈ untilTime B s, ‖(X u).2-(Y u).2‖ ≤ C*q) :
    past B C q X Y s := by
  refine past.intro hs (fun i a j b => ⟨?_,v _ a⟩)
  have p : uIcc j i ⊆ untilTime B s :=
    subset_inter (uIcc_subset_Icc b.1 a.1)
      (fun _ z => (le_trans z.2 (max_le b.2 a.2)))
  rw [sub_sub_sub_comm,x.delta a.1 b.1,y.delta a.1 b.1,
    ←intervalIntegral.integral_sub (x.int b.1 a.1) (y.int b.1 a.1)]
  exact intervalIntegral.norm_integral_le_of_norm_le_const
    (fun t h => v t (p (uIoc_subset_uIcc h)))
end Moves

end
end NewtonI.TwoChords.Residence
