-- Adapted from CoulombR3/Section3/SpreadPersistence.lean for Newton-I §8.7.
import NewtonI.Spread.Dominance
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace NewtonI.Spread
open CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section3 SimpleGraph
open CoulombR3.Section2.Sync FirstEquality Specification
open CoulombR3.Section3.Spread
open VelocityTest hiding gain gain_one gain_pos forward backward still start start' smooth atTime root_eq child
open CoulombR3.Section3.Lag (Circuit charge_pair box content box_mem box_m ball_eq box_eq sphere bounded_box slice_box update_mp patch Branches triangular)
open NewtonI.Lag
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] {G D : SimpleGraph V} {m k n : ℕ} {N M ζ x : ℝ} {w : Sym2 V → ℝ}

open TreeVolume
variable {B : Coarse.Kit} {L : RoughSpatialField}
  {data : RoughFieldData B.Tbar B.T}
  {T R a A d b C r u s D₁ p q t W U Q : ℝ} {z : PhasePoint} {j : RoughPin} {K : ℝ≥0∞}

variable {E X : ℝ} {Z Z' : PhasePoint}

lemma travel (hs : s ∈ B.interval) (ht : t ∈ B.interval) (L : RoughSpatialField)
    (Z Z' : PhasePoint) :
    ‖(move B L t Z - move B L t Z').1 - (move B L s Z - move B L s Z').1‖ ≤
      gain B L * ‖Z-Z'‖ * |t-s| := by
  let F := (L.flow (B.zero) (g:=fun _ => 0) integrableOn_zero).atPhase
  let d := fun r => F Z r - F Z' r
  let W := fun r => L.value r (F Z r).1 - L.value r (F Z' r).1
  obtain ⟨v,w,h⟩ := L.short_difference (B.zero) (g:=fun _ => 0) integrableOn_zero Z Z'
  have a : d t - d s = ∫ u in s..t, ((d u).2,W u) := h s hs t ht
  rw [move_at ht,move_at ht,move_at hs,move_at hs]
  change ‖(d t - d s).1‖ ≤ _
  have b := uIcc_subset_Icc hs ht
  have j : IntegrableOn (fun u => ((d u).2,W u)) (B.interval) := v.snd.integrableOn_Icc.prodMk w
  have i : IntervalIntegrable (fun u => ((d u).2,W u)) volume s t :=
    (j.mono_set b).intervalIntegrable
  let fst := ContinuousLinearMap.fst ℝ R3 R3
  change ‖fst (d t - d s)‖ ≤ _
  rw [a,← fst.intervalIntegral_comp_comm i]
  refine intervalIntegral.norm_integral_le_of_norm_le_const ?_
  intro x m
  have g := b (uIoc_subset_uIcc m)
  exact (norm_snd_le (d x)).trans (forward L (B.zero) g (f:=fun _ => 0) integrableOn_zero Z Z')

def widen (B : Coarse.Kit) (L : RoughSpatialField) (E : ℝ) :=
  E + gain B L * (gain B L * (2*E))

lemma persists (hs : s ∈ B.interval) (ht : t ∈ B.interval)
    (e : 1 ≤ E) (ha : 0 < a) (hb : 0 < b) (ab : a ≤ 2*b) (h : widen B L E ≤ C)
    (m : move B L s Z - move B L s Z' ∈ box (E*a) (E*b))
    (l : |t-s| ≤ a/(4*b)) :
    move B L t Z - move B L t Z' ∈ box (C*a) (C*b) := by
  have ep : 0 < E := by linarith
  have gp := gain_pos B L
  obtain ⟨x,v⟩ := box_mem.mp m
  have u : ‖move B L s Z - move B L s Z'‖ ≤ (2*E)*b := by
    rw [Prod.norm_def]
    exact max_le (x.trans (by nlinarith)) (v.trans (by nlinarith))
  let D := gain B L * (gain B L * (2*E))
  have nn : 0 ≤ D := by unfold D; positivity
  have q : gain B L * ‖Z-Z'‖ ≤ D*b := by
    refine (mul_le_mul_of_nonneg_left ((pull_bound B L s Z Z').trans
      (mul_le_mul_of_nonneg_left u gp.le)) gp.le).trans_eq ?_
    unfold D; ring
  change E+D ≤ C at h
  rw [box_mem]
  constructor
  · refine (norm_le_norm_sub_add _ (move B L s Z - move B L s Z').1).trans
      (le_trans (add_le_add ((travel hs ht L Z Z').trans (mul_le_mul_of_nonneg_right q
       (abs_nonneg _))) x) ?_)
    have c := (le_div_iff₀ (by positivity : 0 < 4*b)).mp l
    have g : D*b*|t-s| ≤ D*a := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (by nlinarith [abs_nonneg (t-s)]) nn
    nlinarith
  exact (norm_snd_le _).trans ((push_bound ..).trans (q.trans (by nlinarith)))

end
end NewtonI.Spread
