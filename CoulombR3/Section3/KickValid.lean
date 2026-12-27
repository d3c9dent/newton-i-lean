import CoulombR3.Section3.KickReversal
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


def speed (N : ℝ) (p : RoughPin) := scale N (pre p).2
def step (N : ℝ) := N ^ (-(1/4:ℝ))

def admitted (N a T C : ℝ) := {p : RoughPin |
  p ∈ domain N T ∧ p.1 ∈ Icc (-roughDelta N) T ∧
  ‖p.2.1‖ + ‖p.2.2‖ + mass N a T p ≤ C * speed N p ∧
  (p.1 ∈ Icc (roughDelta N) (T-roughDelta N) →
    tail N a T (step N) p ≤ C*step N ∧
    speed N p / C ≤ ‖roughKick (force N T) (step N) p‖ ∧
    speed N p / C ≤ ‖roughKick (force N T) (-step N) p‖)}

lemma speed_m (N : ℝ) : Measurable (speed N) :=
  (scale_meas N).comp pre_cont.snd.measurable

lemma speed_le (N : ℝ) (p : RoughPin) : speed N p ≤ 1 := min_le_left .. 

lemma mass_m (N a T : ℝ) : Measurable (mass N a T) :=
  ((force_m N T).norm.stronglyMeasurable.integral_prod_right'
    (ν:=volume.restrict (Icc (-a) T))).measurable

lemma tail_m (N a T h : ℝ) : Measurable (tail N a T h) := by
  let S := {x : RoughPin × ℝ | x.2 ∈ far a T h x.1}
  have ms : MeasurableSet S := (measurable_snd measurableSet_Icc).inter
    (measurableSet_le (measurable_const (a:=h))
      (show Measurable (fun x : RoughPin × ℝ => |x.2-x.1.1|) by fun_prop))
  have m (p : RoughPin) : MeasurableSet (far a T h p) :=
    ms.preimage ((measurable_const (a:=p)).prodMk measurable_id')
  have j : tail N a T h = fun p => ∫ y, S.indicator
      (fun z => ‖uncurry (force N T) z‖) (p,y) := by
    funext p
    rw [tail,←integral_indicator (m p)]
    congr 1
  rw [j]
  exact (((force_m N T).norm.indicator ms).stronglyMeasurable.integral_prod_right').measurable

lemma admitted_m (N a T C : ℝ) : MeasurableSet (admitted N a T C) := by
  have k (d : ℝ) : MeasurableSet
      {p | speed N p / C ≤ ‖roughKick (force N T) d p‖} :=
    measurableSet_le ((speed_m N).div_const C)
      (roughKick_measurable (force_m N T) d).norm
  have l : MeasurableSet {p : RoughPin |
      ‖p.2.1‖ + ‖p.2.2‖ + mass N a T p ≤ C * speed N p} :=
    measurableSet_le ((measurable_snd.fst.norm.add measurable_snd.snd.norm).add (mass_m N a T))
      (measurable_const.mul (speed_m N))
  simp only [admitted,imp_iff_not_or,ofPred_and,ofPred_or]
  exact (md N T).inter ((measurable_fst measurableSet_Icc).inter (l.inter
    ((measurable_fst measurableSet_Icc).compl.union
      ((measurableSet_le (tail_m N a T (step N)) measurable_const).inter
        ((k _).inter (k _))))))

lemma flip_speed (N : ℝ) (p : RoughPin) : speed N (flip p) = speed N p := by
  rw [speed,pre_flip]
  simp [flip,scale,speed]

lemma flip_admitted {C : ℝ} (h : p ∈ admitted N a T C) : flip p ∈ admitted N a T C := by
  have m : mass N a T (flip p) = mass N a T p := by simp [mass,flip_force]
  have f : far a T (step N) (flip p) = far a T (step N) p := rfl
  have l : tail N a T (step N) (flip p) = tail N a T (step N) p := by
    simp only [tail,f,flip_force,Pi.neg_apply,norm_neg]
  simpa only [admitted,mem_ofPred_eq,dom_flip,flip_kick,norm_neg,m,l,flip_speed,
    show (flip p).1 = p.1 from rfl,show (flip p).2.1 = -p.2.1 from rfl,
    show (flip p).2.2 = -p.2.2 from rfl] using h

end Kick

end
end CoulombR3.Section3.TreeVolume
