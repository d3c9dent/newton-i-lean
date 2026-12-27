import CoulombR3.Section3.KickStability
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


def anchor (p : RoughPin) := max p.1 0
def domain (N T : ℝ) := {p : RoughPin | 0 < N ∧ anchor p ≤ T ∧ (pre p).2.1 ≠ 0}
lemma ac : Continuous anchor := continuous_fst.max continuous_const
lemma md (N T : ℝ) : MeasurableSet (domain N T) :=
  (MeasurableSet.const _).inter ((measurableSet_le ac.measurable measurable_const).inter
    (measurableSet_eq_fun pre_cont.snd.fst.measurable measurable_const).compl)
lemma at_pin (h : p ∈ domain N T) : anchor p ∈ Icc 0 T := ⟨le_max_right ..,h.2.1⟩

structure Launch (N T : ℝ) (p : RoughPin) (K : KeplerSolution) : Prop where
  fit : p ∈ domain N T
  time : K.T = T
  size : K.N = N
  pos : K.z (anchor p) = (pre p).2.1
  vel : K.v (anchor p) = p.2.2

lemma exists_launch (h : p ∈ domain N T) : ∃ K, Launch N T p K := by
  obtain ⟨K,u,v,x,y⟩ := KeplerSolution.exists_from_pin h.1 (at_pin h) h.2.2 p.2.2
  exact ⟨K,h,u,v,x,y⟩

def radius (N : ℝ) (p : RoughPin) :=
  2 / (N * ((1/2:ℝ) * ‖p.2.2‖^2 + 2/(N*‖(pre p).2.1‖)))

lemma rad (h : p ∈ domain N T) : 0 < radius N p := by
  have v := h.1
  have w := norm_pos_iff.mpr h.2.2
  unfold radius; positivity

lemma Launch.lower (h : Launch N T p K) (ht : t ∈ Icc 0 T) :
    radius N p ≤ ‖K.z t‖ := by
  have r := h.fit.1
  have w := norm_pos_iff.mpr h.fit.2.2
  have k : t ∈ Icc 0 K.T := h.time.symm ▸ ht
  have zt := K.hz_pos t k
  have e := K.energy_const (h.time.symm ▸ at_pin h.fit) k
  unfold KeplerSolution.energy at e
  rw [h.pos,h.vel,h.size] at e
  have j := le_trans (le_add_of_nonneg_left (by positivity :
    (1/2:ℝ)*‖K.v t‖^2 ≥ 0)) e.le
  rw [div_le_iff₀ (by positivity)] at j
  rw [radius,div_le_iff₀ (by positivity)]
  exact j.trans_eq (by ring)

lemma Launch.same (h : Launch N T p K) (h' : Launch N T p J) (ht : t ∈ Icc 0 T) :
    K.z t = J.z t ∧ K.v t = J.v t := by
  have e := stability h.time h'.time (h.size.trans h'.size.symm) (rad h.fit)
    (fun _ t => ⟨h.lower t,h'.lower t⟩) (at_pin h.fit) ht
  simp only [err,h.pos,h.vel,h'.pos,h'.vel,sub_self,norm_zero,add_zero,zero_mul] at e
  exact ⟨sub_eq_zero.mp (norm_le_zero_iff.mp ((le_add_of_nonneg_right (norm_nonneg _)).trans e)),
    sub_eq_zero.mp (norm_le_zero_iff.mp ((le_add_of_nonneg_left (norm_nonneg _)).trans e))⟩

end Kick

end
end CoulombR3.Section3.TreeVolume
