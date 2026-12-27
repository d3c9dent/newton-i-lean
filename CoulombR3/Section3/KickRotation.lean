import CoulombR3.Section3.KickOrigin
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


lemma rn (g : SO) (x : R3) : ‖matrix g x‖ = ‖x‖ :=
  (iso g).norm_map_of_map_zero (map_zero _) x

lemma rotateK (g : SO) (x : R3) : coulombK (matrix g x) = matrix g (coulombK x) := by
  unfold coulombK
  rw [rn,map_smul]

lemma rotatePre (g : SO) (p : RoughPin) : pre (act (g,p)) = act (g,pre p) := by
  simp [Rotation.act,pre,map_smul]

lemma rotateDomain (g : SO) (p : RoughPin) :
    act (g,p) ∈ domain N T ↔ p ∈ domain N T := by
  have f : (pre (act (g,p))).2.1 = matrix g (pre p).2.1 := by rw [rotatePre]; rfl
  simp only [domain,mem_ofPred_eq,f,←norm_pos_iff,rn]
  rfl

def turn (g : SO) (K : KeplerSolution) : KeplerSolution where
  T := K.T
  hT := K.hT
  N := K.N
  hN := K.hN
  z := fun t => matrix g (K.z t)
  v := fun t => matrix g (K.v t)
  hz_cont := (matrix g).continuous.comp_continuousOn K.hz_cont
  hv_cont := (matrix g).continuous.comp_continuousOn K.hv_cont
  hz_pos := by intro t h; rw [rn]; exact K.hz_pos _ h
  hz_int := by
    intro a ha b hb
    rw [←map_sub,K.hz_int a ha b hb,
      (matrix g).intervalIntegral_comp_comm
        (K.hv_cont.mono (uIcc_subset_Icc ha hb)).intervalIntegrable]
  hv_int := by
    intro a ha b hb
    rw [←map_sub,K.hv_int a ha b hb]
    refine ((matrix g).intervalIntegral_comp_comm
      ((acc_c (rfl : K.T=K.T)).mono (uIcc_subset_Icc ha hb)).intervalIntegrable).symm.trans ?_
    simp only [acc,rotateK,map_smul]

lemma Launch.rot (h : Launch N T p K) (g : SO) :
    Launch N T (act (g,p)) (turn g K) := by
  refine ⟨(rotateDomain ..).mpr h.fit,h.time,h.size,?_,?_⟩
  · rw [rotatePre]
    exact congrArg (matrix g) h.pos
  exact congrArg (matrix g) h.vel

end Kick

end
end CoulombR3.Section3.TreeVolume
