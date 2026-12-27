import CoulombR3.Section3.VolumeRun
import CoulombR3.Section3.RestoreRead
import CoulombR3.Section2.PinBounds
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


variable {N T A s R c a l : ℝ} {z : PhasePoint} {p : RoughPin}
def pre (p : RoughPin) : RoughPin := (p.1, p.2.1 - min p.1 0 • p.2.2, p.2.2)
def scale (N : ℝ) (z : PhasePoint) := FreePin.q N ‖z.1‖ ‖z.2‖
def band (N a : ℝ) (z : PhasePoint) := FreePin.b a N ‖z.1‖ ‖z.2‖
def out (N l : ℝ) (z : PhasePoint) :=
  l⁻¹ * (‖z.1‖^2)⁻¹ + FreePin.W N ‖z.1‖ ‖z.2‖
def start (N a : ℝ) (z : PhasePoint) := FreePin.initial a N ‖z.1‖ ‖z.2‖
def factor (N A : ℝ) := ENNReal.ofReal ((A*Real.log N)⁻¹)
def rate (N a l A s : ℝ) (p : RoughPin) :=
  factor N A *
    ((if p.1 ∈ Icc (-band N a p.2) 0 then ENNReal.ofReal (start N a p.2) else 0) +
    (if p.1 ∈ Ioc 0 s then ENNReal.ofReal (out N l p.2) else 0))
def free (N c R a T A : ℝ) (p : RoughPin) :=
  if (pre p).2 ∈ FreePin.phase N c R then rate N a (blockLen T N) A T (pre p) else 0

lemma pre_cont : Continuous pre := by unfold pre; fun_prop
lemma pre_cast (t : ℝ) (z : PhasePoint) : pre (t,Restoration.castPin t z) = (t,z) := by
  simp [pre,Restoration.castPin]
lemma scale_meas (N : ℝ) : Measurable (scale N) := by
  unfold scale FreePin.q; fun_prop
lemma band_meas (N a : ℝ) : Measurable (band N a) := by
  unfold band FreePin.b FreePin.q; fun_prop
lemma start_meas (N a : ℝ) : Measurable (start N a) := by
  unfold start FreePin.initial FreePin.b FreePin.q; fun_prop
lemma out_meas (N l : ℝ) : Measurable (out N l) := by
  unfold out FreePin.W FreePin.q; fun_prop
lemma phase_meas (N c R : ℝ) : MeasurableSet (FreePin.phase N c R) := by
  unfold FreePin.phase; measurability

lemma rate_meas {X : Type} [MeasurableSpace X] (N a l A : ℝ)
    {f : X → RoughPin} {S : X → ℝ} (m : Measurable f) (h : Measurable S) :
    Measurable (fun x => rate N a l A (S x) (f x)) := by
  apply measurable_const.mul
  have b : MeasurableSet {x | (f x).1 ∈ Icc (-band N a (f x).2) 0} :=
    (measurableSet_le ((band_meas N a).comp m.snd).neg m.fst).inter
      (measurableSet_le m.fst measurable_const)
  have z : MeasurableSet {x | (f x).1 ∈ Ioc 0 (S x)} :=
    (measurableSet_lt (measurable_const (a:=(0:ℝ))) m.fst).inter (measurableSet_le m.fst h)
  exact (Measurable.ite b ((start_meas N a).comp m.snd).ennreal_ofReal measurable_const).add
    (Measurable.ite z ((out_meas N l).comp m.snd).ennreal_ofReal measurable_const)

lemma rate_fin (N a l A s : ℝ) (p : RoughPin) : rate N a l A s p ≠ ⊤ := by
  apply ENNReal.mul_ne_top ENNReal.ofReal_ne_top
  apply ENNReal.add_ne_top.mpr
  constructor <;> split <;> simp

lemma free_meas (N c R a T A : ℝ) : Measurable (free N c R a T A) :=
  Measurable.ite (pre_cont.measurable.snd (phase_meas N c R))
    (rate_meas N a _ A pre_cont.measurable measurable_const) measurable_const

lemma free_fin (N c R a T A : ℝ) (p : RoughPin) : free N c R a T A p ≠ ⊤ := by
  unfold free; split
  · exact rate_fin _ _ _ _ _ _ 
  simp

end
end CoulombR3.Section3.TreeVolume
