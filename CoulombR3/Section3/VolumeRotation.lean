import CoulombR3.Section3.VolumeFree
import CoulombR3.Section3.VolumeTheorem
import CoulombR3.Section2.RoughSO3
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


variable {N T R c a A r u q t y s p d : ℝ} {z z' : PhasePoint}


def turn (g : Rotation.SO) (p : RoughPin) := Rotation.act (g,p)

lemma rot_norm (g : Rotation.SO) (x : R3) : ‖Rotation.matrix g x‖ = ‖x‖ :=
  (Unitary.linearIsometryEquiv g.val).norm_map x

lemma rot_zero (g : Rotation.SO) (x : R3) : Rotation.matrix g x = 0 ↔ x = 0 := by
  rw [←norm_eq_zero,rot_norm,norm_eq_zero]

lemma turn_mp (g : Rotation.SO) : MeasurePreserving (turn g) volume volume := by
  have h := (Unitary.linearIsometryEquiv g.val).measurePreserving
  rw [Measure.volume_eq_prod ℝ (R3 × R3),Measure.volume_eq_prod R3 R3]
  exact (MeasurePreserving.id (volume : Measure ℝ)).prod (h.prod h)

lemma turn_pre (g : Rotation.SO) (p : RoughPin) : pre (turn g p) = turn g (pre p) := by
  simp [pre,turn,Rotation.act]

lemma free_turn (N c R a T A : ℝ) (g : Rotation.SO) (j : RoughPin) :
    free N c R a T A (turn g j) = free N c R a T A j := by
  rw [free,turn_pre]
  simp [free,rate,start,band,out,FreePin.phase,turn,Rotation.act,rot_norm]

lemma slow_turn (a T N ν X : ℝ) (g : Rotation.SO) (j : RoughPin) :
    slowPin a T N ν X (turn g j) = slowPin a T N ν X j := by
  simp [slowPin,slowBox,turn,Rotation.act,rot_norm]

lemma bridge_turn (N d R a T : ℝ) (g : Rotation.SO) (j : RoughPin) :
    bridge N d R a T (turn g j) = bridge N d R a T j := by
  simp [bridge,bridgeReach,bridgeScale,FreePin.box,FreePin.ball,Metric.mem_closedBall,turn,Rotation.act,rot_norm]

def Invariant (μ : Measure RoughPin) := ∀ g : Rotation.SO, MeasurePreserving (turn g) μ μ

lemma invariant {f : RoughPin → ℝ≥0∞} (h : Measurable f)
    (a : ∀ g j, f (turn g j) = f j) : Invariant (volume.withDensity f) := by
  intro g
  have p := turn_mp g
  refine ⟨p.measurable,?_⟩
  ext E he
  rw [Measure.map_apply p.measurable he,withDensity_apply _ (p.measurable he),
    withDensity_apply _ he,←p.setLIntegral_comp_preimage he h]
  exact lintegral_congr fun j => (a g j).symm

lemma Invariant.interior {μ : Measure RoughPin} (a : Invariant μ) (δ T : ℝ) :
    Invariant (roughInteriorLaw δ T μ) := by
  intro g
  exact (a g).restrict_preimage (measurable_fst measurableSet_Icc)

end
end CoulombR3.Section3.TreeVolume
