import CoulombR3.Section3.KickTails
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace CoulombR3.Section3.TreeVolume
open Section1 Section2 Section2.Particles Diagonal Orbit Coordinates
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {n : ℕ}


namespace Kick
open Rotation
variable {N T ρ s t a : ℝ} {K J : KeplerSolution} {p z : RoughPin}


def flip (p : RoughPin) : RoughPin := (p.1,-p.2)
lemma pre_flip (p : RoughPin) : pre (flip p) = flip (pre p) := by
  simp [pre,flip]
  abel
lemma dom_flip : flip p ∈ domain N T ↔ p ∈ domain N T := by
  simp only [domain,mem_ofPred_eq,pre_flip,show anchor (flip p) = anchor p from rfl]
  simp [flip]
lemma negK (x : R3) : coulombK (-x) = -coulombK x := by simp [coulombK]
def opposite (K : KeplerSolution) : KeplerSolution where
  T := K.T
  hT := K.hT
  N := K.N
  hN := K.hN
  z := -K.z
  v := -K.v
  hz_cont := K.hz_cont.neg
  hv_cont := K.hv_cont.neg
  hz_pos := by intro t h; rw [Pi.neg_apply,norm_neg]; exact K.hz_pos _ h
  hz_int := by
    intro a ha b hb
    simp only [Pi.neg_apply,intervalIntegral.integral_neg,←K.hz_int a ha b hb]
    abel
  hv_int := by
    intro a ha b hb
    simp only [Pi.neg_apply,negK,smul_neg,intervalIntegral.integral_neg,←K.hv_int a ha b hb]
    abel

lemma Launch.flip (h : Launch N T p K) :
    Launch N T (flip p) (opposite K) := by
  refine ⟨dom_flip.mpr h.fit,h.time,h.size,?_,?_⟩
  · rw [pre_flip]; exact congrArg Neg.neg h.pos
  exact congrArg Neg.neg h.vel

lemma flip_force (N T : ℝ) (p : RoughPin) : force N T (flip p) = -force N T p := by
  by_cases h : p ∈ domain N T
  · obtain ⟨K,l⟩ := exists_launch h
    rw [l.flip.force_eq,l.force_eq]
    funext t
    by_cases ht : t ∈ Ioc (0:ℝ) T <;> simp [ht,opposite,negK]
  have u := mt dom_flip.mp h
  funext t; simp [force,u,h]

lemma flip_kick (N T d : ℝ) (p : RoughPin) :
    roughKick (force N T) d (flip p) = -roughKick (force N T) d p := by
  simp only [roughKick,flip_force,Pi.neg_apply,intervalIntegral.integral_neg,smul_neg]
  change -p.2.2 + -((2:ℝ) • ∫ t in p.1..p.1+d, force N T p t) = _
  abel

end Kick

end
end CoulombR3.Section3.TreeVolume
