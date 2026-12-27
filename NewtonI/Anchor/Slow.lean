import NewtonI.Anchor.Limit

open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff Interval RealInnerProductSpace
namespace NewtonI.Anchor
open CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section3 SimpleGraph
open NewtonI.Particles
noncomputable section
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 110000
set_option maxRecDepth 5000
set_option synthInstance.maxSize 8192
set_option linter.unusedSectionVars false
variable {N M R T S s t u v a a₀ ρ ρ₀ t₁ t₂ c₀ W d D C K Z : ℝ}
  {B : NewtonBackground} {f : R3 → R3} {z z' : PhasePoint}

attribute [local instance high] smulPair smulPhase
variable {x y : Pair} {X : ℝ → Pair} {F : Cut N ρ} {p₀ p₁ : PhasePoint}
open Predict (potential core)
open Restoration TreeVolume TreeVolume.Kick PinMoment
variable {Z₁ Z₂ : ℝ → Pair} {Y₀ τ Δ : ℝ} {z₁ : R3}
open CoulombR3.Section3.Anchor (Response bootstrap)
open Moment Passage
variable {U : Arc} {E Y L : ℝ}
variable {Z₀ : ℝ → Pair}

def slowFee (B : NewtonBackground) (D : ℝ) (U : Arc) := 1 + slow B D U * 3

lemma slow_nn (B : NewtonBackground) (h : 144 ≤ D) (U : Arc) : 0 ≤ slow B D U := by
  have a : 0 ≤ U.A := by unfold Arc.A;positivity [U.mm,U.QQ,U.pp]
  have l := Real.log_nonneg (show 1 ≤ D by linarith)
  unfold slow multiplier momentFee massFee
  positivity [B.hL0,U.QQ]

lemma Encounter.distinguished (h : Encounter B N ρ D E U Z₀)
    (a : s ∈ U.J₀) (start : ‖x-Z₀ s‖ ≤ E)
    (room : 4 * (slowFee B D U * E) < U.p) :
    ∀ t ∈ U.J₀, ‖run B N ρ s x t-Z₀ t‖ ≤ slowFee B D U * E ∧
      ρ ≤ ‖sep (run B N ρ s x t)‖ := by
  have g := slow_nn B h.high U
  let V := run B N ρ s x
  have i : V s = x := begin_at (Icc_subset_Icc_right h.true.fit a) N ρ x
  have m : 4 * E < U.p := by
    refine lt_of_le_of_lt ?_ room
    exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left h.pe
      (le_add_of_nonneg_right (mul_nonneg g (by norm_num)))) (by norm_num)
  have sx := (pos_dist x (Z₀ s)).trans start
  have d : ‖gap V Z₀ s‖ ≤ E := by rw [gap,i]; exact sx
  have v : ‖delta V Z₀ s‖ ≤ E := by rw [delta,i]; exact (speed_dist x (Z₀ s)).trans start
  apply h.limit a ((mul_le_mul_of_nonneg_left sx (by norm_num : (0:ℝ) ≤ 4)).trans_lt
    (m.trans_le (U.minimal s a)))
  intro t ht r
  have f (u) (hu : u ∈ uIcc s t) : ‖delta V Z₀ u‖ ≤ slow B D U * 3 * E := by
    refine (r.first a ht h.mass (fun u hv => h.rad u (uIcc_subset_Icc a ht hv)) h.theta h.high h.pe u hu).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith only [d,v]) g
  have k := (r.distance f).trans (mul_le_of_le_one_right (by positivity [h.pe]) (unit ht a))
  have l : ‖gap V Z₀ t‖ ≤ slowFee B D U*E := by
    unfold slowFee
    exact (norm_le_norm_sub_add _ (gap V Z₀ s)).trans (by linarith only [k,d])
  refine ⟨(mul_le_mul_of_nonneg_left l (by norm_num)).trans_lt (room.trans_le (U.minimal t ht)),
    dist_bound l ((f t right_mem_uIcc).trans ?_)⟩
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) h.pe

end
end NewtonI.Anchor

