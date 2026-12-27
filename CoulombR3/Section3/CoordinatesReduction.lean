import CoulombR3.Section3.CoordinatesLayout
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace CoulombR3.Section3.Coordinates
open Section1 Section2 Section2.Particles Diagonal Orbit
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {n : ℕ} {a : ℝ}


variable {V : Set (Fin n)}

lemma det_comp [FiniteDimensional ℝ E] (L R : Op E) :
    (L.comp R).det = L.det * R.det :=
  LinearMap.det_comp _ _

namespace Layout
variable (L : Layout V) {b : State n} {x y : Phases V}

theorem secant (ha : 0 ≤ a) (h : L.Fits a) (hn : 0 < (n:ℝ))
    (hx : fill b x ∈ safe 0) (hy : fill b y ∈ safe 0) :
    L.measure b x - L.measure b y =
      slide L.shift (L.matrix ha (coeff a hn hx hy) (x-y)) := by
  rw [measure,measure,← map_sub,sampled L ha h b hn hx,sampled L ha h b hn hy,← map_sub,
    track_sub ha hn hx hy]
  have u : fill b x - fill b y = put V (x-y) := by
    rw [fill,fill,add_sub_add_left_eq_sub,map_sub]
  rw [u]
  rfl

theorem jacobian (ha : 0 ≤ a) (h : L.Fits a) (hn : 0 < (n:ℝ)) (hx : fill b x ∈ safe 0) :
    ContDiffAt ℝ ∞ (L.measure b) x ∧
    HasFDerivAt (L.measure b) ((slide L.shift).comp (L.matrix ha (coeff a hn hx hx))) x ∧
    (fderiv ℝ (L.measure b) x).det = (L.matrix ha (coeff a hn hx hx)).det := by
  have eq : L.measure b =ᶠ[𝓝 x]
      slide L.shift ∘ L.sample ha ∘ track a ∘ fill (V:=V) b := by
    filter_upwards [(fill_deriv b x).continuousAt ((open_safe 0).mem_nhds hx)] with y hy
    exact congrArg (slide L.shift) (sampled L ha h b hn hy)
  obtain ⟨c,d⟩ := smooth_track ha hn hx
  have sd := (slide L.shift).hasFDerivAt.comp x ((L.sample ha).hasFDerivAt.comp x
    (d.comp x (fill_deriv b x)))
  have md := sd.congr_of_eventuallyEq eq
  have ct : ContDiffAt ℝ ∞ (track a ∘ fill b) x := c.comp x (fill_smooth b).contDiffAt
  have st := (L.sample ha).contDiff.contDiffAt.comp x ct
  refine ⟨((slide L.shift).contDiff.contDiffAt.comp x st).congr_of_eventuallyEq eq,md,?_⟩
  rw [md.fderiv,det_comp,slide_det,one_mul]
  rfl

/-- The prefix length may depend on both witnesses. The derivative above
is still the ordinary derivative in all the free initial phases. -/
theorem linear_reduction {D : Set (Phases V)} (hn : 0 < (n:ℝ))
    (safeD : ∀ x ∈ D, fill b x ∈ safe 0)
    (bound : ∀ x ∈ D, ∀ y ∈ D, ∀ (hx : fill b x ∈ safe 0) (hy : fill b y ∈ safe 0),
      ∃ a : ℝ, ∃ ha : 0 ≤ a, L.Fits a ∧
        1/2 ≤ |(L.matrix ha (coeff a hn hx hy)).det|) :
    InjOn (L.measure b) D ∧
      ∀ x ∈ D, ContDiffAt ℝ ∞ (L.measure b) x ∧ 1/2 ≤ |(fderiv ℝ (L.measure b) x).det| := by
  constructor
  · intro x hx y hy eq
    obtain ⟨a,ha,h,e⟩ := bound x hx y hy (safeD x hx) (safeD y hy)
    have k := det_inj _ (abs_pos.mp ((by norm_num : (0:ℝ) < 1/2).trans_le e))
    have q := secant L ha h hn (safeD x hx) (safeD y hy)
    rw [eq,sub_self] at q
    apply sub_eq_zero.mp
    apply k
    apply slide_inj L.shift
    rw [← q,map_zero,map_zero]
  · intro x hx
    obtain ⟨a,ha,h,e⟩ := bound x hx x hx (safeD x hx) (safeD x hx)
    obtain ⟨c,_,u⟩ := jacobian L ha h hn (safeD x hx)
    exact ⟨c,by rwa [u]⟩
end Layout

end
end CoulombR3.Section3.Coordinates
